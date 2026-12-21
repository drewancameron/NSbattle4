"""Analyse split_runs.csv.gz. Each row retains the four bins of a single run."""
import csv
import gzip
from math import cosh, exp, expm1, log, sinh, sqrt
from pathlib import Path

import numpy as np
from scipy.integrate import quad

HERE = Path(__file__).parent
LEVELS = (.4, .625, log(2))
SIZES = (64, 256, 1024, 4096, 16384)


def integral(model, u):
    if model == "copy":
        return 2*expm1(u)
    return 3*expm1(u) - .6*expm1(2*u) - expm1(-3*u)/15


def mirror_density(delta):
    # Direct integration of the parent-child product over reflected ranks.
    # At lag u to the bad partner's exit, w = exp(delta-u) * (sinh u, cosh u).
    def paired(u):
        return 2*exp(-u)*exp(2*(delta-u))*sinh(u)*cosh(u)
    return 2*((2*exp(-delta)-1)*exp(2*delta) + quad(paired, 0, delta)[0])


def predictions(model, grid):
    tail = np.array([integral(model, grid[-1]-s) for s in grid])
    return np.r_[-np.diff(tail), tail[0]]


def save(name, records):
    with (HERE/name).open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(records[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(records)


def fits(sample, model, level, grid, reference):
    # Independent streams across N. WLS weights use estimated MC variances
    # of whole-run totals. Parameter SEs treat these variances as known.
    n, means, se, rounded = np.array(sample).T
    y = means if grid == "nominal" else means - rounded + reference
    for power in (.5, 1.):
        for free in (False, True):
            x = n**(-power)
            design = np.column_stack([np.ones(len(n)), x]) if free else x[:, None]
            a = design[:-1]/se[:-1, None]
            cov = np.linalg.inv(a.T@a)
            offset = 0 if free else reference
            beta = cov @ a.T @ ((y[:-1]-offset)/se[:-1])
            pred = offset + design@beta
            sd = sqrt(se[-1]**2 + design[-1]@cov@design[-1])
            ratio = (n[-1]/n[-2])**power
            yield dict(model=model, t=level, grid=grid, power=power, free=free,
                       theta=beta[0] if free else reference, theta_se=sqrt(cov[0,0]) if free else 0,
                       slope=beta[-1], slope_se=sqrt(cov[-1,-1]),
                       train_chi2=(((pred[:-1]-y[:-1])/se[:-1])**2).sum(),
                       holdout_N=int(n[-1]), observed=y[-1], predicted=pred[-1],
                       residual_se=sd, residual_z=(y[-1]-pred[-1])/sd,
                       extrapolated=(ratio*y[-1]-y[-2])/(ratio-1),
                       extrapolated_se=np.hypot(ratio*se[-1], se[-2])/(ratio-1))


def main():
    cells = {}
    with gzip.open(HERE/"split_runs.csv.gz", "rt") as stream:
        for row in csv.DictReader(stream):
            model, n, level = row["model"], int(row["N"]), int(row["level"])
            cell = cells.setdefault((model, n, level), [])
            values = [int(row[field]) for field in ("q1","q2","q3","q4","total")]
            if len(cell) != int(row["rep"]) or sum(values[:4]) != values[-1]:
                raise ValueError("inconsistent replicate or split total")
            cell.append(values)
    if len(cells) != 2*len(SIZES)*len(LEVELS) or len({len(v) for v in cells.values()}) != 1:
        raise ValueError("incomplete split experiment")
    results, regressions = [], []
    for model in ("mirror", "copy"):
        for level, t in enumerate(LEVELS):
            grid = np.linspace(0., t, 5)
            ref = predictions(model, grid)
            if model == "mirror":
                for u in grid:
                    np.testing.assert_allclose(quad(mirror_density, 0, u)[0],
                                               integral(model, u), atol=2e-14, rtol=0)
            sample = []
            for n in SIZES:
                observed = np.array(cells[model,n,level])/(n-1)
                rounded = predictions(model, np.floor(n*grid)/n)
                cov = np.cov(observed, rowvar=False)
                np.testing.assert_allclose(cov[:4,:4].sum(), cov[-1,-1], rtol=1e-11)
                mean = observed.mean(axis=0)
                mcse = np.sqrt(cov.diagonal()/len(observed))
                sample.append([n,mean[-1],mcse[-1],rounded[-1]])
                for i, key in enumerate(("q1","q2","q3","q4","total")):
                    bias = mean[i]-ref[i]
                    results.append(dict(model=model,t=t,N=n,field=key,runs=len(observed),
                        mean=mean[i],mcse=mcse[i],sd=sqrt(cov[i,i]),target=ref[i],bias=bias,
                        rmse=np.sqrt(np.mean((observed[:,i]-ref[i])**2)),scaled=sqrt(n)*bias,
                        floored=rounded[i],scaled_floor=sqrt(n)*(mean[i]-rounded[i]),
                        **{f"cov_q{j+1}": cov[i,j] for j in range(4)}))
            for convention in ("nominal", "floor-adjusted"):
                regressions.extend(fits(sample, model, t, convention, ref[-1]))
    save("split_summary.csv", results)
    save("split_fits.csv", regressions)


if __name__ == "__main__":
    main()
