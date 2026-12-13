# Joint stopping time and posterior calibration

The 6,000 trajectories pair the fixed horizon with the first strict hit from the same run. Each setting has 500 independent replicates. G0 uses matching centered Gaussians. G5 uses separate centers and noncommuting prior and likelihood covariances. Both use four Metropolis attempts and the proposal covariance in the fixture. The tolerance is chosen separately for each model and horizon so that the deterministic crossing is exactly $H$. [Gaussian reference and crossing calculation](coverage.py) · [Fixtures and physical simulator](evidence.py)

## Paired stopping-time and evidence fluctuations

At $a=e^{-H}$ the cut has likelihood $\ell(a)$ and mean likelihood $\rho(H)/a=Z\delta/((1+\delta)a)$. Each run gives a pair $O=(\sqrt N(K/N-H),\sqrt N(\widehat Z_K-Z))$. Its prediction $P$ uses the same trajectory at event $NH$, with $V=\sqrt N(\mu_{NH}(L)-\rho(H)/a)$, $E=\sqrt N(\widehat Z_{NH}-Z)$ and $c=(1+\delta)a\ell(a)$. Then $P=(((1+\delta)aV-\delta E)/c,E)$. The table gives coordinatewise $\sqrt{\mathrm{mean}((O-P)^2)}$ and the sample cross-covariance within each pair. The CSV includes both diagonal entries of both matrices. [All matrix entries and interval estimates](posterior_calibration.csv)

| Model | H | N | RMS time residual | RMS evidence residual | Observed cross-covariance | Predicted cross-covariance |
|---|---:|---:|---:|---:|---:|---:|
| G0 | 1 | 32 | 0.1470 | 0.00913 | -0.1005 | -0.1012 |
| G0 | 1 | 128 | 0.0811 | 0.00699 | -0.1113 | -0.1090 |
| G0 | 1 | 512 | 0.0397 | 0.00445 | -0.1070 | -0.1063 |
| G0 | 4 | 32 | 0.1314 | 0.00003 | -0.1385 | -0.1387 |
| G0 | 4 | 128 | 0.0677 | 0.00002 | -0.1692 | -0.1690 |
| G0 | 4 | 512 | 0.0343 | 0.00001 | -0.1482 | -0.1481 |
| G5 | 1 | 32 | 0.2488 | 0.01727 | -0.1405 | -0.1528 |
| G5 | 1 | 128 | 0.1253 | 0.01183 | -0.1405 | -0.1481 |
| G5 | 1 | 512 | 0.0740 | 0.01009 | -0.1707 | -0.1712 |
| G5 | 4 | 32 | 0.1992 | 0.00007 | -0.2655 | -0.2587 |
| G5 | 4 | 128 | 0.0974 | 0.00005 | -0.2611 | -0.2604 |
| G5 | 4 | 512 | 0.0506 | 0.00003 | -0.2579 | -0.2558 |

The time and evidence residuals decrease across the three populations in all four model/horizon comparisons. For G5 at $H=1$, the time residual falls from 0.249 at $N=32$ to 0.074 at $N=512$. At the larger population the observed and predicted cross-covariances are −0.1707 and −0.1712. Resampling whole trajectory pairs 2,000 times per setting gives pointwise 95% percentile intervals for the observed minus predicted covariance entries. Twelve of the 36 intervals exclude zero, including six time variances, five cross-covariances and one evidence variance. The entries and intervals within each setting share the same trajectories. [Paired covariance estimates and intervals](posterior_calibration.csv)

## Posterior interval coverage

We use $f_1(x)=\sin(x_1+0.3x_2)$ and $f_2(x)=\cos(x_1+0.3x_2)$. For $b=(1,0.3)$ and the analytic Gaussian posterior with mean $m$ and covariance $S$, their expectations are the imaginary and real parts of $\exp(i b^\top m-b^\top S b/2)$. The estimate includes the exact-width dead sum and post-replacement live remainder in both numerator and denominator. The backward fit shares the first $\min(N,\lceil4\sqrt N\rceil)$ initial particles across the likelihood, sine and cosine marks. The ratio Jacobian uses the observed evidence and posterior estimates. The reported standard errors divide by $\sqrt N$. [Estimator](posterior.py) · [Study implementation](posterior_study.py)

Each cell gives marginal coverage of a nominal 95% interval in percent, with its pointwise 95% Wilson Monte Carlo interval in brackets. The endpoint and mark comparisons share the same seeds. For G5 at $H=1,N=32$, cosine coverage was 90.6% at the fixed horizon and 91.0% at the strict hit. At $N=512$ the corresponding coverages were 95.4% and 96.0%.

| Model | H | N | Fixed sine | Fixed cosine | Strict sine | Strict cosine |
|---|---:|---:|---:|---:|---:|---:|
| G0 | 1 | 32 | 95.4 [93.2, 96.9] | 95.2 [93.0, 96.8] | 95.6 [93.4, 97.1] | 95.2 [93.0, 96.8] |
| G0 | 1 | 128 | 94.8 [92.5, 96.4] | 95.0 [92.7, 96.6] | 95.0 [92.7, 96.6] | 94.8 [92.5, 96.4] |
| G0 | 1 | 512 | 94.8 [92.5, 96.4] | 95.0 [92.7, 96.6] | 94.8 [92.5, 96.4] | 94.2 [91.8, 95.9] |
| G0 | 4 | 32 | 96.4 [94.4, 97.7] | 95.4 [93.2, 96.9] | 96.4 [94.4, 97.7] | 95.4 [93.2, 96.9] |
| G0 | 4 | 128 | 96.4 [94.4, 97.7] | 93.8 [91.3, 95.6] | 96.4 [94.4, 97.7] | 93.8 [91.3, 95.6] |
| G0 | 4 | 512 | 94.8 [92.5, 96.4] | 94.8 [92.5, 96.4] | 94.8 [92.5, 96.4] | 94.8 [92.5, 96.4] |
| G5 | 1 | 32 | 94.2 [91.8, 95.9] | 90.6 [87.7, 92.9] | 94.0 [91.6, 95.8] | 91.0 [88.2, 93.2] |
| G5 | 1 | 128 | 95.2 [93.0, 96.8] | 95.2 [93.0, 96.8] | 95.4 [93.2, 96.9] | 95.4 [93.2, 96.9] |
| G5 | 1 | 512 | 96.0 [93.9, 97.4] | 95.4 [93.2, 96.9] | 96.2 [94.1, 97.6] | 96.0 [93.9, 97.4] |
| G5 | 4 | 32 | 96.4 [94.4, 97.7] | 96.2 [94.1, 97.6] | 96.4 [94.4, 97.7] | 96.2 [94.1, 97.6] |
| G5 | 4 | 128 | 96.0 [93.9, 97.4] | 95.4 [93.2, 96.9] | 96.0 [93.9, 97.4] | 95.4 [93.2, 96.9] |
| G5 | 4 | 512 | 97.2 [95.4, 98.3] | 97.0 [95.1, 98.2] | 97.2 [95.4, 98.3] | 97.0 [95.1, 98.2] |

## Posterior contrasts and fitted variance

For the difference $f_1-f_2$, the variance estimate is $\widehat C_{11}+\widehat C_{22}-2\widehat C_{12}$, using the fitted posterior covariance on the original scale. The table gives 95% interval coverage in percent and the ratio of the mean fitted contrast variance to the sample variance of the observed contrast errors. A ratio above one indicates that the mean fitted variance was larger in these runs. [All contrasts and Wilson intervals](posterior_calibration.csv)

| Model | H | N | Fixed coverage | Strict coverage | Fixed variance ratio | Strict variance ratio |
|---|---:|---:|---:|---:|---:|---:|
| G0 | 1 | 32 | 94.6 | 94.0 | 1.112 | 1.111 |
| G0 | 1 | 128 | 96.4 | 96.6 | 1.146 | 1.149 |
| G0 | 1 | 512 | 96.6 | 96.6 | 1.101 | 1.099 |
| G0 | 4 | 32 | 96.2 | 96.2 | 1.279 | 1.279 |
| G0 | 4 | 128 | 96.0 | 96.0 | 1.158 | 1.158 |
| G0 | 4 | 512 | 94.6 | 94.6 | 1.027 | 1.027 |
| G5 | 1 | 32 | 92.6 | 92.6 | 1.321 | 1.298 |
| G5 | 1 | 128 | 95.0 | 95.0 | 1.364 | 1.343 |
| G5 | 1 | 512 | 94.8 | 95.2 | 1.157 | 1.165 |
| G5 | 4 | 32 | 94.8 | 94.6 | 1.726 | 1.726 |
| G5 | 4 | 128 | 95.6 | 95.6 | 1.366 | 1.365 |
| G5 | 4 | 512 | 97.4 | 97.4 | 1.293 | 1.293 |

Across the three contrasts, two endpoints and 12 settings, the 72 variance ratios range from 1.027 to 1.830. At $N=512,H=4$ on G5 the strict ratios are 1.203 for sine, 1.504 for cosine and 1.293 for their difference. The corresponding coverages are 97.2%, 97.0% and 97.4% at both endpoints. All six Wilson intervals have lower endpoints above 95%. With the automatic budgets of 23, 46 and 91 anchors at the three populations, the expected numbers of selected anchors inside a true prior mass of $e^{-4}$ are 0.42, 0.84 and 1.67. The study varies the budget together with the physical population, so their effects cannot be isolated from these runs.

Sixty-two of the 72 pointwise Wilson intervals contain 95%. The three contrasts and the two endpoints are dependent within each setting. These measurements use two Gaussian fixtures and four Metropolis attempts. [Summary](posterior_calibration.csv) · [Per-trajectory errors and covariance matrices](posterior_runs.csv.gz)

For each contrast the archive summary also gives the mean error, mean squared error, the ratio of mean fitted variance to mean squared error, and a paired 95% bootstrap interval for the fitted-to-empirical variance ratio. Fifty-two of the 72 pointwise variance-ratio intervals have lower endpoints above one.

For G5 cosine at $H=1,N=32$, the mean errors were −0.00004 fixed and +0.00068 strict, and the mean squared errors were 0.00882 and 0.00889. The fixed variance ratio was 1.34 [1.17, 1.56] and the strict ratio was 1.33 [1.16, 1.54]. In those same runs, coverage was below nominal. Coverage depends on the joint distribution of the error and its fitted standard error on each trajectory. At $H=4,N=512$ the strict variance-ratio intervals for G5 are [1.07, 1.36] for sine, [1.34, 1.71] for cosine and [1.15, 1.47] for their difference. [Bias, mean squared error and paired variance-ratio intervals](posterior_calibration.csv)

## Reproduction

The study uses PCG64 with `SeedSequence([20261213, model_index, H, N, replicate])`, in G0, G5 order. The run used Python 3.14.3, NumPy 2.4.1 and SciPy 1.17.1. Each archive row identifies the seed by model, horizon, population and replicate. It stores the first strict event, threshold, boundary likelihood, centered and scaled observed and predicted pairs, unscaled posterior errors, and both fitted posterior covariance matrices. The seed schedule and simulator reproduce the original positions when needed. The summary can be regenerated directly from that archive. Matching seeds reproduce the physical trajectories used in the earlier study wherever its archived seed schedule agrees. [Earlier Gaussian study](RESULTS.md)

```sh
VECLIB_MAXIMUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 numerical/posterior_study.py --workers 5
python3 numerical/posterior_study.py --summarize
python3 -m unittest discover -s numerical
```
