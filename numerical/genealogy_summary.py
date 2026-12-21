"""Recompute G3 tables from the archived paired study and verify the seed replay."""
import csv
import gzip
import math
from pathlib import Path

import numpy as np

from .coverage import CRITICAL, crossing_reference
from .evidence import fixture
from .genealogy_study import CONTRASTS, HERE, SCENARIOS
from .posterior_study import SETTINGS

REPORTS = ("evidence", "sin", "cos", "sin_minus_cos")
HITS = ("time", "survival", "conditional_L", "mass_L")
ENDPOINTS = ("fixed", "strict")


def verify(d):
    """Check every paired K, error and archived posterior anchor entry, in seed order."""
    base = np.flatnonzero(d["scenario"] == "base")
    with gzip.open(HERE/"posterior_runs.csv.gz", "rt") as stream:
        for i, row in zip(base, csv.DictReader(stream), strict=True):
            if any(str(d[x][i]) != row[x] for x in ("model", "H", "N", "rep")):
                raise ValueError("seed mismatch")
            n = d["N"][i]
            if d["k"][i].tolist() != [n*d["H"][i], int(row["K"])]:
                raise ValueError("event mismatch")
            for j, name in enumerate(ENDPOINTS):
                ref = [float(row[name+"_"+k]) for k in
                       ("error_sin","error_cos","var_sin","cov_sin_cos","var_cos")]
                actual = [*d["error"][i,j,1:], *(d["anchor"][i,j,1:,1:][np.triu_indices(2)]/n)]
                np.testing.assert_allclose(actual, ref, atol=2e-14, rtol=2e-13)
                key = "predicted_e" if j == 0 else "observed_e"
                np.testing.assert_allclose(d["error"][i,j,0]*math.sqrt(n), float(row[key]), atol=2e-13)
    np.testing.assert_allclose(d["hit_g2"][:,2,2], d["hit_g3"][:,2,2], atol=3e-14)
    for key in ("g3", "anchor", "hit_g3"):
        if not np.isfinite(d[key]).all() or np.linalg.eigvalsh(d[key]).min() < -1e-12:
            raise ValueError(f"bad Gram matrix in {key}")
    print(f"Matched {len(base)} archived runs and both endpoints.")


def write(name, rows):
    with (HERE/("genealogy_"+name+".csv")).open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(rows[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def se(x):
    return x.std(ddof=1) / math.sqrt(len(x))


def covered(errors, variance, n):
    return (variance > 0) & (abs(errors)*math.sqrt(n) <= CRITICAL*np.sqrt(np.maximum(0., variance)))


def compare(meta, names, transform, errors, g3, other, calibration, entries):
    n = meta["N"]
    m = len(errors)
    scaled = math.sqrt(n)*(errors-errors.mean(axis=0))
    for i, name in enumerate(names):
        # Influence terms for MC errors of differences, including covariance estimation.
        for j in range(i, len(names)):
            u = scaled[:,i]*scaled[:,j]*m/(m-1)
            a, b = g3[:,i,j], other[:,i,j]
            entries.append(dict(**meta, x=name, y=names[j], empirical=u.mean(),
                g3=a.mean(), other=b.mean(), g3_gap_se=se(a-u), other_gap_se=se(b-u),
                paired_se=se(a-b), g3_sd=a.std(ddof=1), other_sd=b.std(ddof=1)))
    for i, c in enumerate(transform):
        e = errors @ c
        a, b = g3 @ c @ c, other @ c @ c
        empirical = n*e.var(ddof=1)
        ca, cb = covered(e,a,n), covered(e,b,n)
        r = dict(**meta, contrast=names[i] if i < len(names) else "sin_minus_cos",
                 runs=m, bias=e.mean(), sd=e.std(ddof=1), rmse=np.sqrt(np.mean(e**2)),
                 scaled_variance=empirical)
        for key, v, hit in (("g3",a,ca), ("other",b,cb)):
            r[key+"_coverage"] = hit.mean()
            r[key+"_mcse"] = se(hit)
            r[key+"_nonpositive"] = int((v <= 0).sum())
            r[key+"_ratio"] = v.mean()/empirical
            r[key+"_fit_bias"] = v.mean()-empirical
            r[key+"_fit_sd"] = v.std(ddof=1)
            r[key+"_fit_rmse"] = np.sqrt(np.mean((v-empirical)**2))
        pair = ca.astype(float)-cb
        calibration.append(dict(**r, paired_coverage_diff=pair.mean(), paired_mcse=se(pair),
                                paired_fit_diff=(a-b).mean(), paired_fit_mcse=se(a-b)))


def warnings(d, groups, idx, training, j, meta):
    n = meta["N"]
    # Calibration labels are never used to choose thresholds. Train on the first
    # half of the corresponding baseline cell, then freeze cutoffs for all stresses.
    for i, (c,name) in enumerate(zip(CONTRASTS,REPORTS)):
        e = d["error"][idx,j] @ c
        v = d["g3"][idx,j] @ c @ c
        hit = covered(e, v, n)
        variables = [("share", 1), ("effective", -1), ("founders", -1), ("largest", 1),
                     ("copy", 1), ("tie", 1), ("jump", -1), ("log_peak", 1)]
        for key, direction in variables:
            x = d[key][:,j]
            if x.ndim == 2:
                x = x[:,i]
            threshold = math.log(20) if key == "log_peak" else direction*np.quantile(direction*x[training], .9)
            alarm = x[idx] >= threshold if key == "log_peak" else direction*x[idx] > direction*threshold
            if key in ("share", "effective"):
                alarm |= d["zero"][idx,j,i]
            groups.append(dict(**meta, contrast=name, alarm=key, threshold=threshold,
                held_out=len(hit), alarm_count=int(alarm.sum()), frequency=alarm.mean(),
                coverage=hit.mean(), covered_alarms=int((alarm & hit).sum()),
                coverage_if_alarm=hit[alarm].mean() if alarm.any() else None,
                coverage_if_quiet=hit[~alarm].mean() if not alarm.all() else None,
                misses=int((~hit).sum()), quiet_misses=int((~alarm & ~hit).sum()),
                missed_fraction=(~alarm)[~hit].mean() if not hit.all() else None))


def summarize(d):
    calibration, entries, groups, timing = [], [], [], []
    def select(name, h, n, scenario):
        return np.flatnonzero((d["model"] == name) & (d["H"] == h) & (d["N"] == n)
                              & (d["scenario"] == scenario))
    cases = [(*s, "base") for s in SETTINGS]
    cases += [(name, 8 if stress == "depleted" else 4, 128, stress)
              for name in ("G0","G5") for stress in SCENARIOS[1:]]
    for name, h, n, scenario in cases:
        idx = select(name,h,n,scenario)
        train = select(name,min(h,4),n,"base")
        if not len(idx) or not np.array_equal(d["rep"][idx], np.arange(len(idx))):
            raise ValueError("incomplete replicates")
        train = train[:len(train)//2]
        held = idx[len(train):] if scenario == "base" else idx
        base = dict(model=name,H=h,N=n,scenario=scenario)
        for j, endpoint in enumerate(ENDPOINTS):
            meta = dict(**base, endpoint=endpoint, comparator="anchor", cap_misses="")
            compare(meta,REPORTS[:3],CONTRASTS,d["error"][idx,j],d["g3"][idx,j],
                    d["anchor"][idx,j],calibration,entries)
            warnings(d, groups, held, train, j, dict(**base, endpoint=endpoint))
            g3, anchor = d["g3_ns"][idx,j]/1e6, d["anchor_ns"][idx,j]/1e6
            timing.append(dict(**base,endpoint=endpoint, g3_median_ms=np.median(g3),
                anchor_median_ms=np.median(anchor), paired_ratio_median=np.median(anchor/g3),
                paired_diff_ms=(anchor-g3).mean(), paired_diff_mcse=se(anchor-g3),
                **{key: d[key][idx,j].mean() for key in
                   ("founders","reset25","reset50","reset75","largest","copy","tie","moved","jump","midrank")}))
        if h == 1 and scenario == "base":
            z, delta, level = crossing_reference(name, fixture(name), .5)
            np.testing.assert_allclose(d["level"][idx], level, rtol=1e-13)
            a = math.exp(-.5)
            mass = z*delta/(1+delta)
            meta = dict(**base,endpoint="capped",comparator="g2",cap_misses=int((~d["success"][idx]).sum()))
            compare(meta,HITS,np.eye(4),d["hit_value"][idx]-[.5,a,mass/a,mass],
                    d["hit_g3"][idx],d["hit_g2"][idx],calibration,entries)
    for out, rows in (("calibration",calibration), ("covariance",entries),
                      ("warnings",groups), ("timing",timing)):
        write(out, rows)


if __name__ == "__main__":
    with np.load(HERE/"genealogy_runs.npz") as archive:
        data = dict(archive)
    verify(data)
    summarize(data)
