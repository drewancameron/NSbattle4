"""Paired mirror levels at log(2) - x/sqrt(N). Run from the project root."""
import gzip
from math import log, pi, sqrt

import numpy as np
from scipy.special import ndtr

from split_rates import HERE, predictions, save

X = np.array([4., 3., 2., 1.5, 1., .75, .5, .25, 0.])
B = log(2)
SIGMA = sqrt(151/120 - B)
FIELDS = ("q1", "q2", "q3", "q4", "total")
HEADER = "model,N,seed,rep,level,q1,q2,q3,q4,total,k,post"


def positive_part(x):
    """E[(Z-x)_+] for centred normal Z of variance F(log 2)-log 2."""
    return SIGMA*np.exp(-.5*(x/SIGMA)**2)/sqrt(2*pi) - x*ndtr(-x/SIGMA)


def jumps():
    # Integrate the candidate slope change over each limiting lag interval.
    lag = np.linspace(B, 0., 5)
    primitive = 2*(np.exp(lag) - np.exp(-3*lag)/3)
    bins = -np.diff(primitive)
    np.testing.assert_allclose(bins.sum(), 31/12, atol=1e-14, rtol=0)
    return np.r_[bins, bins.sum()]


def read_runs(name, sizes, reps):
    with gzip.open(HERE/name, "rt") as stream:
        if stream.readline().strip() != HEADER:
            raise ValueError("wrong window schema")
        rows = np.loadtxt(stream, delimiter=",", dtype=np.int64, encoding="utf-8",
                          converters={0: {"mirror": 1}.__getitem__})
    for n, runs in zip(sizes, rows.reshape(len(sizes), reps, len(X), 12), strict=True):
        k = np.floor(n*(B-X/sqrt(n))).astype(int)
        if not (np.all(runs[:, :, :3] == [1, n, 1361000+n])
                and np.all(runs[:, :, 3] == np.arange(reps)[:, None])
                and np.all(runs[:, :, 4] == np.arange(len(X)))
                and np.all(runs[:, :, 10] == k)):
            raise ValueError("unpaired runs or incorrect terminal index")
        counts, post = runs[:, :, 5:10], runs[:, :, 11]
        if (np.any(counts < 0) or np.any(counts % 2)
                or np.any(counts[:, :, :4].sum(axis=2) != counts[:, :, 4])):
            raise ValueError("invalid ordered-pair counts")
        # Even without observing J beyond the last level, the censored J
        # determines every earlier post count on the same trajectory.
        if (np.any(post[:, -1] > k[-1])
                or np.any(post != np.maximum(0, k - (k[-1] - post[:, -1:])))):
            raise ValueError("inconsistent clearance times")
        yield n, counts/(n-1), post/sqrt(n)


def summarize(n, counts, post):
    t = B - X/sqrt(n)
    grid = t[:, None]*np.arange(5)/4
    rounded = np.floor(n*grid)/n
    nominal = np.array([predictions("mirror", g) for g in grid])
    target = np.array([predictions("mirror", g) for g in rounded])
    scaled = sqrt(n)*(counts-target)
    x_grid = sqrt(n)*(B-rounded[:, -1])
    jump = jumps()
    predicted = positive_part(x_grid)[:, None]*jump
    diff = scaled - scaled[:, :1, :]
    corrected = diff - (post - post[:, :1])[:, :, None]*jump
    # Save all covariances across both bins and terminal levels, including
    # the paired total and the post-clearance covariate in the same run.
    values = np.dstack((counts, post))
    cov = np.cov(values.reshape(len(values), -1), rowvar=False)
    keys = [f"x{x:g}_{f}" for x in X for f in (*FIELDS, "post")]
    matrix = [dict(N=n, field=k, **dict(zip(keys, row, strict=True)))
              for k, row in zip(keys, cov, strict=True)]
    np.testing.assert_allclose(cov.reshape(len(X), 6, -1)[:, :4, :].sum(axis=1),
                               cov[4::6], rtol=1e-10, atol=1e-14)
    reports = []
    for i, x in enumerate(X):
        for j, field in enumerate(FIELDS):
            def se(a):
                return a[:, i, j].std(ddof=1)/sqrt(len(a))
            reports.append(dict(N=n, runs=len(values), x=x, t=t[i], k=int(rounded[i, -1]*n),
                x_grid=x_grid[i], field=field, mean=counts[:, i, j].mean(), mcse=se(counts),
                nominal=nominal[i, j], floored=target[i, j], scaled=scaled[:, i, j].mean(),
                scaled_se=se(scaled), paired=diff[:, i, j].mean(), paired_se=se(diff),
                positive_post=(post[:, i] > 0).mean(), mean_post=post[:, i].mean(),
                jump=jump[j], predicted=predicted[i, j],
                predicted_paired=predicted[i, j]-predicted[0, j],
                residual=corrected[:, i, j].mean(), residual_se=se(corrected)))
    # Check the archived matrix against all reported paired uncertainties.
    # Baseline and current indices coincide at x=4, so take a submatrix
    # with both copies before forming the contrast.
    for i in range(len(X)):
        for j in range(len(FIELDS)):
            ids = [6*i+j, j, 6*i+5, 5]
            block = cov[np.ix_(ids, ids)]
            weights = np.array([[sqrt(n), 0, 0, 0],
                                [sqrt(n), -sqrt(n), 0, 0],
                                [sqrt(n), -sqrt(n), -jump[j], jump[j]]])
            row = reports[i*len(FIELDS)+j]
            expected = [row[key]**2 for key in ("scaled_se", "paired_se", "residual_se")]
            np.testing.assert_allclose(np.diag(weights @ block @ weights.T)/len(values),
                                       expected, rtol=1e-10, atol=1e-14)
    return reports, matrix


def main():
    table, covariance = [], []
    for name, sizes, reps in [
            ("split_window.csv.gz", (256, 1024, 4096, 16384), 20000),
            ("split_window_holdout.csv.gz", (65536,), 10000)]:
        for n, counts, post in read_runs(name, sizes, reps):
            rows, matrix = summarize(n, counts, post)
            table.extend(rows)
            covariance.extend(matrix)
            r = rows[-1]
            print(f"N={n:5d}  x=0 minus x=4  {r['paired']:.5f} +/- {r['paired_se']:.5f}"
                  f"  Gaussian prediction {r['predicted_paired']:.5f}"
                  f"  post residual {r['residual']:.5f} +/- {r['residual_se']:.5f}")
    save("split_window_summary.csv", table)
    save("split_window_cov.csv", covariance)


if __name__ == "__main__":
    main()
