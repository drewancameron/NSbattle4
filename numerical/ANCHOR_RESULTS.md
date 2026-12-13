# Initial-anchor variance study

At N=512, m=91, the nominal 95% intervals at the first strict stop covered the evidence on 94.4–95.8% of runs and the log evidence on 94.5–95.8% across the four settings. On G5 at H=4, median replay time fell from 305 ms to 12.7 ms.

For individual runs the fitted variances differed from dense replay. At N=512 the paired RMS difference was 11.4–14.5% of mean dense variance. Doubling the anchor budget lowered it to 6.2–8.8%. At H=4 the primary budget left at most one anchor in the deepest cell at every tested population and strict endpoint. That cell contributed zero innovation variance even when aggregate interval coverage was near 95%.

## Estimator and study design

Each physical run supplies its initial iid positions and the completed event k. The cheaper fit takes the first m labels, fits the strict mass cuts and all four MH attempts on those m positions, and runs the backward recursion through floor(mk/N) cells. The initial response variance uses all m anchors. Each cell contributes the response variance among its admitted anchors divided by m. A cell with zero or one admitted anchor contributes zero. The evidence estimate and the first strict hit use the full N-particle run. The standard errors are sqrt(V̂/N) for evidence and sqrt(V̂/N)/Ẑ for its logarithm.

The primary budget is m = min(N, ceil(4√N)). The G0 and displaced, correlated G5 models and matched thresholds at H=1 and H=4 are given in the [original study](RESULTS.md). For N=32,64,128 we replayed all 24,000 archived initializations against the saved totals, stopping indices and dense estimates. For N=512 we simulated 1,000 additional independent trajectories per model and horizon. The first 128 in each such cell also received a dense fit.

For a saved physical record, run `python3 numerical/evidence.py saved_run.npz --anchors auto` or pass a specific initial-label count with `--anchors M`. Even at m=N, the anchor fit takes the innovation variances on the admitted initial positions. Dense replay takes them on the post-replacement physical live cloud at each event.

## Coverage and variance

![Evidence coverage and variance calibration at the first strict hit across population sizes.](anchor_calibration.svg)

Intervals are nominally 95%. Brackets following coverage give pointwise 95% Wilson intervals. The variance ratio divides the mean primary fitted V̂ by N times the across-run sample variance of the exact reported total. Its brackets are paired percentile intervals from 2,000 bootstrap resamples of complete replicates. The last column gives the percent of fits whose deepest cell admits zero anchors, then the percent admitting at most one.

| Model | H | N | m | Endpoint | Evidence coverage (%) | Log coverage (%) | Variance ratio | Empty / ≤1 (%) |
|---|---:|---:|---:|---|---|---|---|---:|
| G0 | 1 | 32 | 23 | fixed | 95.5 [94.6, 96.4] | 94.5 [93.4, 95.4] | 1.119 [1.052, 1.189] | 0.0 / 0.0 |
| G0 | 1 | 32 | 23 | strict | 95.5 [94.6, 96.4] | 94.5 [93.5, 95.5] | 1.122 [1.056, 1.194] | 0.0 / 0.0 |
| G0 | 1 | 64 | 32 | fixed | 95.5 [94.5, 96.3] | 95.8 [94.8, 96.6] | 1.050 [0.989, 1.120] | 0.0 / 0.0 |
| G0 | 1 | 64 | 32 | strict | 95.5 [94.4, 96.3] | 95.7 [94.7, 96.5] | 1.051 [0.990, 1.121] | 0.0 / 0.0 |
| G0 | 1 | 128 | 46 | fixed | 94.9 [93.8, 95.8] | 94.8 [93.7, 95.6] | 1.039 [0.982, 1.106] | 0.0 / 0.0 |
| G0 | 1 | 128 | 46 | strict | 94.8 [93.7, 95.7] | 94.8 [93.8, 95.7] | 1.038 [0.981, 1.105] | 0.0 / 0.0 |
| G0 | 1 | 512 | 91 | fixed | 95.8 [94.4, 96.9] | 95.6 [94.1, 96.7] | 1.088 [1.002, 1.189] | 0.0 / 0.0 |
| G0 | 1 | 512 | 91 | strict | 95.8 [94.4, 96.9] | 95.8 [94.4, 96.9] | 1.089 [1.003, 1.192] | 0.0 / 0.0 |
| G0 | 4 | 32 | 23 | fixed | 94.8 [93.7, 95.7] | 94.4 [93.3, 95.3] | 1.109 [1.043, 1.180] | 100.0 / 100.0 |
| G0 | 4 | 32 | 23 | strict | 94.8 [93.7, 95.7] | 94.4 [93.3, 95.3] | 1.109 [1.043, 1.180] | 100.0 / 100.0 |
| G0 | 4 | 64 | 32 | fixed | 94.1 [93.0, 95.1] | 94.1 [93.0, 95.1] | 1.027 [0.961, 1.097] | 100.0 / 100.0 |
| G0 | 4 | 64 | 32 | strict | 94.1 [93.0, 95.1] | 94.1 [93.0, 95.1] | 1.027 [0.961, 1.097] | 100.0 / 100.0 |
| G0 | 4 | 128 | 46 | fixed | 95.3 [94.3, 96.2] | 95.0 [93.9, 95.8] | 1.041 [0.979, 1.110] | 100.0 / 100.0 |
| G0 | 4 | 128 | 46 | strict | 95.3 [94.3, 96.2] | 95.0 [93.9, 95.8] | 1.041 [0.979, 1.110] | 99.8 / 100.0 |
| G0 | 4 | 512 | 91 | fixed | 95.1 [93.6, 96.3] | 94.9 [93.4, 96.1] | 1.087 [1.005, 1.183] | 0.0 / 100.0 |
| G0 | 4 | 512 | 91 | strict | 95.1 [93.6, 96.3] | 94.9 [93.4, 96.1] | 1.087 [1.005, 1.183] | 0.0 / 100.0 |
| G5 | 1 | 32 | 23 | fixed | 95.8 [94.8, 96.5] | 95.6 [94.6, 96.4] | 1.140 [1.068, 1.225] | 0.0 / 0.0 |
| G5 | 1 | 32 | 23 | strict | 95.5 [94.4, 96.3] | 95.5 [94.4, 96.3] | 1.146 [1.073, 1.230] | 0.0 / 0.0 |
| G5 | 1 | 64 | 32 | fixed | 95.7 [94.7, 96.5] | 95.9 [94.9, 96.6] | 1.102 [1.040, 1.172] | 0.0 / 0.0 |
| G5 | 1 | 64 | 32 | strict | 95.5 [94.4, 96.3] | 95.9 [94.9, 96.6] | 1.105 [1.042, 1.175] | 0.0 / 0.0 |
| G5 | 1 | 128 | 46 | fixed | 95.9 [94.9, 96.6] | 95.9 [94.9, 96.6] | 1.195 [1.124, 1.274] | 0.0 / 0.0 |
| G5 | 1 | 128 | 46 | strict | 95.7 [94.7, 96.5] | 96.0 [95.0, 96.8] | 1.196 [1.124, 1.276] | 0.0 / 0.0 |
| G5 | 1 | 512 | 91 | fixed | 95.4 [93.9, 96.5] | 95.3 [93.8, 96.4] | 1.063 [0.969, 1.167] | 0.0 / 0.0 |
| G5 | 1 | 512 | 91 | strict | 95.3 [93.8, 96.4] | 95.4 [93.9, 96.5] | 1.063 [0.968, 1.167] | 0.0 / 0.0 |
| G5 | 4 | 32 | 23 | fixed | 95.5 [94.5, 96.3] | 95.7 [94.7, 96.5] | 1.181 [1.111, 1.257] | 100.0 / 100.0 |
| G5 | 4 | 32 | 23 | strict | 95.5 [94.5, 96.3] | 95.7 [94.7, 96.5] | 1.181 [1.111, 1.257] | 100.0 / 100.0 |
| G5 | 4 | 64 | 32 | fixed | 95.5 [94.5, 96.3] | 95.3 [94.3, 96.1] | 1.134 [1.073, 1.210] | 100.0 / 100.0 |
| G5 | 4 | 64 | 32 | strict | 95.5 [94.5, 96.3] | 95.3 [94.3, 96.1] | 1.134 [1.073, 1.210] | 100.0 / 100.0 |
| G5 | 4 | 128 | 46 | fixed | 96.2 [95.3, 97.0] | 96.0 [95.1, 96.8] | 1.112 [1.044, 1.189] | 100.0 / 100.0 |
| G5 | 4 | 128 | 46 | strict | 96.2 [95.3, 97.0] | 96.0 [95.1, 96.8] | 1.112 [1.044, 1.189] | 97.2 / 100.0 |
| G5 | 4 | 512 | 91 | fixed | 94.4 [92.8, 95.7] | 94.4 [92.8, 95.7] | 1.028 [0.937, 1.133] | 0.0 / 100.0 |
| G5 | 4 | 512 | 91 | strict | 94.4 [92.8, 95.7] | 94.5 [92.9, 95.8] | 1.028 [0.937, 1.133] | 0.0 / 100.0 |

## Paired comparison with dense replay

The mean difference and RMS difference between the two fitted root-N variances are shown as percentages of the paired mean dense estimate. Dense coverage uses exactly these paired runs. The coverage difference is primary minus dense, in percentage points. Its conservative 95% interval combines 97.5% exact binomial intervals for each of the two discordance probabilities (Bonferroni).

| Model | H | N | Endpoint | Pairs | Mean difference (%) | RMS difference (%) | Dense coverage (%) | Coverage difference (pp) |
|---|---:|---:|---|---:|---:|---:|---:|---:|
| G0 | 1 | 32 | fixed | 2000 | +0.59 | 13.60 | 95.5 | +0.10 [-0.70, +0.90] |
| G0 | 1 | 32 | strict | 2000 | +0.62 | 13.62 | 95.4 | +0.15 [-0.67, +0.97] |
| G0 | 1 | 64 | fixed | 2000 | +3.05 | 15.82 | 95.4 | +0.10 [-0.83, +1.02] |
| G0 | 1 | 64 | strict | 2000 | +3.08 | 15.83 | 95.5 | -0.10 [-1.02, +0.83] |
| G0 | 1 | 128 | fixed | 2000 | +3.58 | 15.28 | 94.5 | +0.45 [-0.42, +1.32] |
| G0 | 1 | 128 | strict | 2000 | +3.61 | 15.29 | 94.3 | +0.45 [-0.45, +1.35] |
| G0 | 1 | 512 | fixed | 128 | +1.87 | 12.20 | 97.7 | +0.00 [-4.87, +4.87] |
| G0 | 1 | 512 | strict | 128 | +1.88 | 12.20 | 97.7 | +0.00 [-4.87, +4.87] |
| G0 | 4 | 32 | fixed | 2000 | +1.80 | 14.28 | 94.8 | +0.00 [-0.73, +0.73] |
| G0 | 4 | 32 | strict | 2000 | +1.80 | 14.28 | 94.8 | +0.00 [-0.73, +0.73] |
| G0 | 4 | 64 | fixed | 2000 | +2.79 | 16.15 | 94.3 | -0.20 [-1.03, +0.63] |
| G0 | 4 | 64 | strict | 2000 | +2.79 | 16.15 | 94.3 | -0.20 [-1.03, +0.63] |
| G0 | 4 | 128 | fixed | 2000 | +4.13 | 15.52 | 94.7 | +0.65 [-0.24, +1.53] |
| G0 | 4 | 128 | strict | 2000 | +4.13 | 15.52 | 94.7 | +0.65 [-0.24, +1.53] |
| G0 | 4 | 512 | fixed | 128 | +2.98 | 11.44 | 94.5 | +0.78 [-3.36, +4.88] |
| G0 | 4 | 512 | strict | 128 | +2.98 | 11.44 | 94.5 | +0.78 [-3.36, +4.88] |
| G5 | 1 | 32 | fixed | 2000 | +1.25 | 14.21 | 95.6 | +0.15 [-0.67, +0.97] |
| G5 | 1 | 32 | strict | 2000 | +1.25 | 14.20 | 95.5 | -0.10 [-0.93, +0.74] |
| G5 | 1 | 64 | fixed | 2000 | +3.14 | 16.73 | 95.7 | +0.00 [-0.87, +0.87] |
| G5 | 1 | 64 | strict | 2000 | +3.15 | 16.74 | 95.5 | -0.05 [-0.93, +0.83] |
| G5 | 1 | 128 | fixed | 2000 | +5.40 | 16.81 | 95.8 | +0.05 [-0.77, +0.87] |
| G5 | 1 | 128 | strict | 2000 | +5.44 | 16.82 | 95.7 | +0.00 [-0.87, +0.87] |
| G5 | 1 | 512 | fixed | 128 | +3.28 | 12.86 | 94.5 | +0.00 [-4.87, +4.87] |
| G5 | 1 | 512 | strict | 128 | +3.30 | 12.86 | 94.5 | -0.78 [-4.88, +3.36] |
| G5 | 4 | 32 | fixed | 2000 | +1.63 | 14.73 | 95.5 | +0.00 [-0.80, +0.80] |
| G5 | 4 | 32 | strict | 2000 | +1.63 | 14.73 | 95.5 | +0.00 [-0.80, +0.80] |
| G5 | 4 | 64 | fixed | 2000 | +4.10 | 16.86 | 95.7 | -0.20 [-1.06, +0.67] |
| G5 | 4 | 64 | strict | 2000 | +4.10 | 16.86 | 95.7 | -0.20 [-1.06, +0.67] |
| G5 | 4 | 128 | fixed | 2000 | +5.84 | 17.30 | 95.7 | +0.60 [-0.37, +1.56] |
| G5 | 4 | 128 | strict | 2000 | +5.84 | 17.30 | 95.7 | +0.60 [-0.37, +1.56] |
| G5 | 4 | 512 | fixed | 128 | +5.43 | 14.48 | 94.5 | -0.78 [-6.19, +4.75] |
| G5 | 4 | 512 | strict | 128 | +5.43 | 14.48 | 94.5 | -0.78 [-6.19, +4.75] |

## Larger anchor budget at N=512

Each of the 1,000 trajectories in a setting also received a fit at m=182 (ceil(8√N)). Both columns use the full collection of runs. The final two columns compare fits with the dense estimator on the 128 paired runs, relative to their mean dense variance.

| Model | H | Endpoint | Evidence coverage m=91 (%) | Evidence coverage m=182 (%) | Paired RMS m=91 (%) | Paired RMS m=182 (%) |
|---|---:|---|---|---|---:|---:|
| G0 | 1 | fixed | 95.8 [94.4, 96.9] | 95.5 [94.0, 96.6] | 12.20 | 7.04 |
| G0 | 1 | strict | 95.8 [94.4, 96.9] | 95.6 [94.1, 96.7] | 12.20 | 7.04 |
| G0 | 4 | fixed | 95.1 [93.6, 96.3] | 94.9 [93.4, 96.1] | 11.44 | 6.19 |
| G0 | 4 | strict | 95.1 [93.6, 96.3] | 94.9 [93.4, 96.1] | 11.44 | 6.19 |
| G5 | 1 | fixed | 95.4 [93.9, 96.5] | 95.3 [93.8, 96.4] | 12.86 | 7.99 |
| G5 | 1 | strict | 95.3 [93.8, 96.4] | 95.2 [93.7, 96.4] | 12.86 | 7.99 |
| G5 | 4 | fixed | 94.4 [92.8, 95.7] | 94.7 [93.1, 95.9] | 14.48 | 8.77 |
| G5 | 4 | strict | 94.4 [92.8, 95.7] | 94.7 [93.1, 95.9] | 14.48 | 8.77 |

## Replay cost

Separate fresh Python processes timed G5 at its fixed horizon. Each time is the median over three independent physical records (identical records across methods), excluding simulation, imports and disk input. Replay includes reconstructing the exact completed total. Fit alone uses the anchors and endpoint. RSS is the process high-water mark in MiB, including interpreter, imported libraries and the physical run. Parentheses show its increase from just before the first fit. An increase of zero means the process stayed within its previous peak. The timing CSV also gives the range across the three records.

For fixed dimension, horizon and attempt count, the fit takes $O(m^3)$ time and $O(m^2)$ workspace. The primary budget gives $O(N^{3/2})$ time and $O(N)$ workspace. Computing the exact total from a saved run adds $O(N+k)$ time and storage. The N=1024 runs measure cost only.

| N | H | Dense replay (ms) | Anchor replay (ms) | Anchor fit alone (ms) | Replay speedup | Dense RSS | Anchor RSS |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 128 | 1 | 5.0 | 1.6 | 1.1 | 3.1× | 98.1 (+0.6) | 97.7 (+0.0) |
| 128 | 4 | 20.0 | 4.6 | 3.2 | 4.3× | 101.7 (+4.2) | 97.5 (+0.0) |
| 512 | 1 | 58.1 | 4.4 | 2.3 | 13.1× | 129.9 (+32.4) | 97.6 (+0.1) |
| 512 | 4 | 305.0 | 12.7 | 7.1 | 24.0× | 180.2 (+82.2) | 98.1 (+0.3) |
| 1024 | 1 | 818.4 | 8.1 | 3.8 | 101.5× | 228.4 (+130.8) | 98.2 (+0.7) |
| 1024 | 4 | 4433.5 | 22.4 | 11.4 | 198.3× | 425.1 (+326.7) | 99.2 (+0.7) |

## Reproduction

The N≤128 rows reuse the seeds documented in [RESULTS.md](RESULTS.md). N=512 uses PCG64 with SeedSequence([20261213, model index, H, N, replicate, 8329]). The recorded timing environment used Darwin arm64, Python 3.14.3 and NumPy 2.4.1, with VECLIB_MAXIMUM_THREADS=1 and OPENBLAS_NUM_THREADS=1. We independently regenerated the full physical run at replicate indices 0, 999 and 1999 in each archived setting, checking its initial cloud, both event indices, totals and dense fits against the archive.

```sh
VECLIB_MAXIMUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 numerical/anchor_study.py --workers 4
python3 numerical/anchor_study.py --summarize
```

[Endpoint records](anchor_runs.csv.gz) · [Timings](anchor_timings.csv) · [Code](anchor_study.py)
