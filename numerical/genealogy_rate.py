"""Separate G3 empirical centring, exact width and latent Gram errors for G0, H=1."""

import argparse
import csv
import math
from concurrent.futures import ProcessPoolExecutor

import numpy as np
from scipy.special import i0e

from .coverage import SEED
from .evidence import fixture, simulate
from .genealogy import _indices, replay
from .genealogy_study import HERE


def evidence_limit(cells):
    """Radial midpoint quadrature of the G5.61 variance, G0 proposal variance 1/8.

    For active prior ranks z < r, d w / d(log r) = P_r w. The terminal
    condition is w = r L. Sites joining at r=z have value z L(z).
    """
    terminal = math.exp(-1)
    m = round(terminal*cells)
    edges = np.r_[np.linspace(0, terminal, m+1), np.linspace(terminal, 1, cells-m+1)[1:]]
    widths = np.diff(edges)
    z = (edges[:-1]+edges[1:])/2
    radius = np.sqrt(-2*np.log1p(-z))
    # Angular Gaussian integral as in clock_excess_quadrature, with MH acceptance.
    weights = i0e(8*np.outer(radius, radius))*np.exp(-4*(radius[:,None]-radius)**2)
    weights *= 8*widths/np.maximum(1-z[:,None], 1-z)
    prefix = weights.cumsum(axis=1)
    response = (1-z)*np.maximum(terminal,z)
    innovations = drift = 0.
    for i in range(m,cells):
        r = z[i]
        k = i+1
        hold = 1-prefix[:k,i]+.5*weights[:k,i]
        kernel = weights[:k,:k]

        def move(x):
            for _ in range(4):
                x = hold*x + np.einsum("ij,j->i",kernel,x) - .5*kernel[:,i]*x[i]
            return x

        # Only the new midpoint has not yet joined at the left edge.
        live = response[:k]
        half = math.log(r/edges[i])
        middle = live + half*move(live)
        middle[i] = live[i]
        step = math.log(edges[k]/edges[i])
        w = widths[:k]/r
        w[-1] *= .5
        drift = max(drift,abs(w@middle-r*(1-r/2)))
        innovations += step*(w@(middle-w@middle)**2)
        deriv = move(middle)
        live[:-1] += step*deriv[:-1]
        live[i] += (step-half)*deriv[i]
    return widths@(response-widths@response)**2 + innovations, max(drift,abs(widths@response-.5))


def components(run):
    """At k=N there is no terminal tail. Use the right endpoint in totalStepError."""
    n = len(run.initial)
    sites = np.vstack([run.initial,run.births[:n]])
    x = np.exp(-run.model.potential(sites)/2)
    fit = replay(run,n,x[:,None])
    founder, deleted, _ = _indices(run,n)
    live_before = np.r_[x[:n].sum(),np.cumsum(x[n:]-x[deleted]) + x[:n].sum()][:-1]
    empirical = (live_before-x[deleted])/(n-1)
    v = np.exp(-np.arange(1,n+1)/n)
    start = np.r_[np.zeros(n,dtype=int),np.arange(1,n+1)]
    end = np.full(2*n,n)
    end[deleted] = np.arange(n)

    def exposure(a):
        prefix = np.r_[0.,np.cumsum(a)]
        return prefix[end]-prefix[start]

    def gram(m, initial):
        # Each surviving site contributes -v_j (L-m_j)/(N-1).
        parts = (exposure(v*m)-x*exposure(v))/(n-1)
        parts[:n] += x[:n]-initial
        parts[n:] += v*(x[n:]-m)
        score = np.bincount(founder,weights=parts,minlength=n)
        return score@score/n

    latent = gram(1-v/2,.5)
    initial_only = gram(1-v/2,x[:n].mean())
    fitted = gram(empirical,x[:n].mean())
    exact = fit.total_scores[:,0]
    return fit.totals[0], latent, initial_only, fitted, exact@exact/n


def batch(job):
    n, start, count = job
    model = fixture("G0")
    rows = []
    for rep in range(start,start+count):
        seed = np.random.SeedSequence([SEED,0,1,n,rep])
        run = simulate(model,n,4,np.random.Generator(np.random.PCG64(seed)),fixed_k=n)
        rows.append(components(run))
    return rows


def analyse(rows, target, cells, mean_error):
    out = []
    for key, data in rows.items():
        n = int(key)
        z, latent, initial_only, fitted, observed = data.T
        empirical = n*z.var(ddof=1)
        square = n*(z-z.mean())**2*len(z)/(len(z)-1)
        results = dict(N=n, runs=len(z), empirical=empirical, target=target,
                       cells=cells, mean_error=mean_error,
                       row_gap=empirical-target, row_gap_se=square.std(ddof=1)/math.sqrt(len(z)),
                       paired_gap=observed.mean()-empirical,
                       paired_gap_se=(observed-square).std(ddof=1)/math.sqrt(len(z)))
        for name, x in [("latent",latent-target),("initial",initial_only-latent),
                        ("survivor",fitted-initial_only),("centering",fitted-latent),
                        ("width",observed-fitted),("full",observed-target)]:
            results[name+"_bias"] = x.mean()
            results[name+"_sd"] = x.std(ddof=1)
            results[name+"_bias_se"] = results[name+"_sd"]/math.sqrt(len(x))
            results[name+"_rmse"] = np.sqrt(np.mean(x**2))
        out.append(results)
    with (HERE/"genealogy_rate.csv").open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(out[0]), lineterminator="\n")
        w.writeheader()
        w.writerows(out)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--reps", type=int, default=2000)
    parser.add_argument("--summarize", action="store_true")
    args = parser.parse_args()
    archive = HERE/"genealogy_rate_runs.npz"
    if not args.summarize:
        rows = {}
        with ProcessPoolExecutor(max_workers=args.workers) as pool:
            for n in (32,128,512,2048):
                jobs = [(n,j,min(10,args.reps-j)) for j in range(0,args.reps,10)]
                rows[str(n)] = np.concatenate(list(pool.map(batch,jobs)))
                print(n,rows[str(n)].mean(axis=0),flush=True)
        np.savez_compressed(archive,**rows)
    for cells in (128,256,512,1024):
        target, error = evidence_limit(cells)
        print(cells,target,error,flush=True)
    with np.load(archive) as rows:
        analyse(rows,target,cells,error)
