# Within-run evidence interval coverage

24,000 independent physical sampler runs produced 2,000 paired fixed and strict-stop observations per model, horizon and population size. Each interval uses the variance fitted from its own recorded prefix. The same trajectory supplies the two endpoints in each pair.

## Gaussian references

Both likelihoods have peak one. G0 has identity prior and likelihood covariances and coincident centres. G5 uses a centred prior with covariance diag(1, 4), a likelihood centred at (1, 0) with covariance [[2, 1], [1, 2]], and the same Gaussian random-walk proposal covariance I/8 as G0. Every replacement uses four attempts.

| Model | H | Exact Gaussian Z | Matched δ |
|---|---:|---:|---:|
| G0 | 1 | 0.5 | 1.50265030108 |
| G0 | 4 | 0.5 | 0.0376628178233 |
| G5 | 1 | 0.352124273516 | 2.69610239688 |
| G5 | 4 | 0.352124273516 | 0.0538691955676 |

At prior mass a = exp(−H), the matched δ is R(H)/(Z−R(H)). The G0 remainder fraction R(H)/Z equals 2a−a². For G5, whitening by the likelihood covariance turns the cut into a disk. The code inverts its bivariate Gaussian prior probability and evaluates its posterior probability R(H)/Z by one-dimensional quadrature. This computation also checks the analytic G0 crossing. The fitted variance uses recorded initial anchors and each realized live cloud. The threshold is fixed before sampling. Equality continues the run, and a hit may occur beyond H.

## Results

Across the 12 strict-stop settings, the nominal 95% evidence intervals covered in 94.3–95.7% of runs and the log-evidence intervals covered in 93.8–95.8%. For displaced G5 at H=1 and N=128, the mean fitted variance divided by the across-run variance on the same scale was 1.13 [1.07, 1.21].

![Fixed and stopped evidence and log-evidence coverage and variance calibration by fixture, horizon and live population.](coverage.svg)

V̂ is the mean fitted root-N variance. Vrows is N times the across-run sample variance of the completed total (divisor replicates−1). The ratio interval uses 2,000 percentile bootstrap resamples of independent runs within each cell, retaining the fit and total together. A bootstrap interval is unavailable if any resample has zero empirical variance. Coverage is in percent, with pointwise 95% Wilson intervals. The nominal intervals are centred at the reported estimate on the evidence or log-evidence scale, with standard errors sqrt(V̂run/N) and sqrt(V̂run/N)/Ẑ. Each replicate receives equal weight.

| Model | H | N | Endpoint | Mean k/N | Evidence coverage [95%] | Log coverage [95%] |
|---|---:|---:|---|---:|---:|---:|
| G0 | 1 | 32 | fixed | 1.000 | 95.5 [94.4, 96.3] | 94.5 [93.4, 95.4] |
| G0 | 1 | 32 | strict | 1.007 | 95.4 [94.4, 96.2] | 94.5 [93.4, 95.4] |
| G0 | 1 | 64 | fixed | 1.000 | 95.4 [94.4, 96.2] | 95.7 [94.7, 96.5] |
| G0 | 1 | 64 | strict | 1.004 | 95.5 [94.6, 96.4] | 95.6 [94.6, 96.4] |
| G0 | 1 | 128 | fixed | 1.000 | 94.5 [93.4, 95.4] | 94.5 [93.4, 95.4] |
| G0 | 1 | 128 | strict | 1.001 | 94.3 [93.3, 95.3] | 94.3 [93.3, 95.3] |
| G0 | 4 | 32 | fixed | 4.000 | 94.8 [93.7, 95.7] | 94.4 [93.3, 95.3] |
| G0 | 4 | 32 | strict | 4.012 | 94.8 [93.7, 95.7] | 94.4 [93.3, 95.3] |
| G0 | 4 | 64 | fixed | 4.000 | 94.3 [93.2, 95.2] | 93.8 [92.6, 94.7] |
| G0 | 4 | 64 | strict | 4.004 | 94.3 [93.2, 95.2] | 93.8 [92.6, 94.7] |
| G0 | 4 | 128 | fixed | 4.000 | 94.7 [93.6, 95.6] | 94.3 [93.3, 95.3] |
| G0 | 4 | 128 | strict | 4.002 | 94.7 [93.6, 95.6] | 94.3 [93.3, 95.3] |
| G5 | 1 | 32 | fixed | 1.000 | 95.6 [94.6, 96.4] | 95.7 [94.7, 96.5] |
| G5 | 1 | 32 | strict | 1.002 | 95.5 [94.6, 96.4] | 95.5 [94.5, 96.3] |
| G5 | 1 | 64 | fixed | 1.000 | 95.7 [94.7, 96.5] | 95.5 [94.6, 96.4] |
| G5 | 1 | 64 | strict | 0.999 | 95.5 [94.5, 96.3] | 95.5 [94.6, 96.4] |
| G5 | 1 | 128 | fixed | 1.000 | 95.8 [94.8, 96.6] | 95.8 [94.8, 96.5] |
| G5 | 1 | 128 | strict | 1.000 | 95.7 [94.7, 96.5] | 95.7 [94.7, 96.5] |
| G5 | 4 | 32 | fixed | 4.000 | 95.5 [94.5, 96.3] | 95.5 [94.4, 96.3] |
| G5 | 4 | 32 | strict | 4.011 | 95.5 [94.5, 96.3] | 95.4 [94.4, 96.2] |
| G5 | 4 | 64 | fixed | 4.000 | 95.7 [94.7, 96.5] | 95.3 [94.3, 96.2] |
| G5 | 4 | 64 | strict | 4.005 | 95.7 [94.7, 96.5] | 95.3 [94.3, 96.2] |
| G5 | 4 | 128 | fixed | 4.000 | 95.7 [94.7, 96.5] | 95.8 [94.8, 96.5] |
| G5 | 4 | 128 | strict | 4.004 | 95.7 [94.7, 96.5] | 95.8 [94.8, 96.5] |

## Variance and fitted anchors

| Model | H | N | Endpoint | Mean V̂ | Vrows | V̂/Vrows [95%] | Mean min. anchors | Zero anchors (%) |
|---|---:|---:|---|---:|---:|---:|---:|---:|
| G0 | 1 | 32 | fixed | 0.08330 | 0.07489 | 1.11 [1.05, 1.19] | 12.00 | 0.0 |
| G0 | 1 | 32 | strict | 0.08328 | 0.07466 | 1.12 [1.05, 1.19] | 11.60 | 0.0 |
| G0 | 1 | 64 | fixed | 0.08050 | 0.07904 | 1.02 [0.96, 1.08] | 23.00 | 0.0 |
| G0 | 1 | 64 | strict | 0.08048 | 0.07892 | 1.02 [0.96, 1.08] | 23.36 | 0.0 |
| G0 | 1 | 128 | fixed | 0.07879 | 0.07852 | 1.00 [0.95, 1.07] | 47.00 | 0.0 |
| G0 | 1 | 128 | strict | 0.07878 | 0.07860 | 1.00 [0.94, 1.07] | 46.92 | 0.0 |
| G0 | 4 | 32 | fixed | 0.08230 | 0.07555 | 1.09 [1.03, 1.17] | 0.00 | 100.0 |
| G0 | 4 | 32 | strict | 0.08230 | 0.07555 | 1.09 [1.03, 1.17] | 0.00 | 100.0 |
| G0 | 4 | 64 | fixed | 0.07999 | 0.08005 | 1.00 [0.93, 1.07] | 1.00 | 0.0 |
| G0 | 4 | 64 | strict | 0.07999 | 0.08005 | 1.00 [0.93, 1.07] | 0.99 | 1.1 |
| G0 | 4 | 128 | fixed | 0.07818 | 0.07821 | 1.00 [0.94, 1.06] | 2.00 | 0.0 |
| G0 | 4 | 128 | strict | 0.07818 | 0.07821 | 1.00 [0.94, 1.06] | 2.00 | 0.0 |
| G5 | 1 | 32 | fixed | 0.10378 | 0.09217 | 1.13 [1.06, 1.20] | 12.00 | 0.0 |
| G5 | 1 | 32 | strict | 0.10382 | 0.09174 | 1.13 [1.06, 1.21] | 11.71 | 0.0 |
| G5 | 1 | 64 | fixed | 0.09944 | 0.09308 | 1.07 [1.01, 1.13] | 23.00 | 0.0 |
| G5 | 1 | 64 | strict | 0.09945 | 0.09287 | 1.07 [1.01, 1.14] | 23.53 | 0.0 |
| G5 | 1 | 128 | fixed | 0.09649 | 0.08510 | 1.13 [1.07, 1.21] | 47.00 | 0.0 |
| G5 | 1 | 128 | strict | 0.09648 | 0.08504 | 1.13 [1.07, 1.21] | 47.00 | 0.0 |
| G5 | 4 | 32 | fixed | 0.10326 | 0.08886 | 1.16 [1.10, 1.24] | 0.00 | 100.0 |
| G5 | 4 | 32 | strict | 0.10326 | 0.08886 | 1.16 [1.10, 1.24] | 0.00 | 100.0 |
| G5 | 4 | 64 | fixed | 0.09846 | 0.09035 | 1.09 [1.03, 1.16] | 1.00 | 0.0 |
| G5 | 4 | 64 | strict | 0.09846 | 0.09035 | 1.09 [1.03, 1.16] | 0.95 | 5.2 |
| G5 | 4 | 128 | fixed | 0.09493 | 0.09039 | 1.05 [0.99, 1.12] | 2.00 | 0.0 |
| G5 | 4 | 128 | strict | 0.09493 | 0.09039 | 1.05 [0.99, 1.12] | 1.98 | 0.0 |

The anchor count is the minimum over fitted cells j=0,…,k−1. The cell at j=0 admits all initial anchors. At j>0 the empirical fraction of initial potentials at or below an anchor must be strictly less than exp(−j/N). Once N exp(−j/N) ≤ 1, every fitted move has weight zero. The physical sampler continues to use its survivor and Gaussian proposals throughout.

## Reproduction

The master seed is 20261213. Each PCG64 stream uses a NumPy SeedSequence with entropy [master seed, model index (G0=0, G5=1), integer H, N, zero-based replicate]. The compressed CSV retains one row per endpoint, including variance components, event and minimum anchor count. The auxiliary C1 estimator uses a different sampling scheme. All coverage figures here concern the within-run estimator.

Recorded analysis environment used Python 3.14.3, NumPy 2.4.1 and SciPy 1.17.1. At 95% coverage, 2000 independent runs give a Monte Carlo standard error of 0.49 percentage points per endpoint.

```sh
python3 numerical/coverage.py --replicates 2000 --workers 4
python3 numerical/coverage.py --summarize
```
