# What a single genealogy says about uncertainty

21 December 2026 · [Estimator and Lean results](../research/particle-landscape/inference.md) · [Replay](genealogy.py) · [Calibration](genealogy_calibration.csv) · [Joint covariance](genealogy_covariance.csv) · [Warnings](genealogy_warnings.csv) · [Timings](genealogy_timing.csv)

**At $N=512$ the G3 evidence intervals covered 94.0–95.2% of strict reports across the four Gaussian settings.** The sine-minus-cosine intervals covered 94.0–95.2% as well. Small populations were less reliable. At $N=32$, G5 and $H=1$, the signed contrast covered 89.6% of strict reports with G3 and 92.6% with anchors. Mean variance calibration alone missed some of these differences. A high concentration of fitted variance in a few founders failed to identify most interval misses in held-out data.

## Matched trajectories

We reran the [posterior experiment](POSTERIOR_RESULTS.md) using its 6,000 PCG64 seeds. Each of G0 and G5 has 500 independent replicates at each $H=1,4$ and $N=32,128,512$. Both use four attempts with proposal covariance $I/8$. Within a trajectory we paired the report after $NH$ events with the first uncapped post-replacement index $K\ge1$ satisfying $R_K<\delta S_K$. The model-specific tolerance puts the deterministic crossing at $H$. The two endpoints are dependent and can agree closely, particularly at $H=4$. We verified every $K$, both evidence errors, both posterior error vectors and both anchor posterior matrices against the [earlier archive](posterior_runs.csv.gz).

[The simulator](evidence.py) now saves the actual parent **slot** at every event, including when a move succeeds, and the number of accepted attempts. The dead contribution uses the victim's old family. The newborn inherits its parent's family. Old archives still work for the anchor fit. A positive-length G3 replay rejects a missing parent log because a successful endpoint does not identify the seed.

The sparse [replay](genealogy.py) keeps all founders. A site born at event $b$ and deleted at $d$ contributes to the survivor sum on $b<j<d$. An initial site has $b=0$, and a terminal survivor has $d=k+1$. Prefix differences of $\Delta_j m^-_j$ over those events give the whole survivor correction, even across repeated uses of one slot. The same interval length gives each site's exposure for the seed control. We reduce site contributions by founder. This takes $O(N+k)$ work and storage for a fixed number of marks in this array implementation. The [tests](test_genealogy.py) include a dense translation of the [pilot](../research/particle-landscape/pilot.cpp), checks across prefixes, signed mixed reports, repeated columns, tied seeds, cap failures, zero horizon, constants, posterior scores and Gram positivity.

For marks $\sin(x_1+0.3x_2)$ and $\cos(x_1+0.3x_2)$, both estimators use the observed ratio Jacobian on the same completed totals. Anchors use the first $\min(N,\lceil4\sqrt N\rceil)$ initial sites. The Gram matrices and empirical covariances are on the root-$N$ scale. The nominal 95% intervals divide each fitted standard deviation by $\sqrt N$. All runs remain in the denominator. We count nonpositive variance fits as uncovered and record them separately. No baseline total or posterior contrast had a zero G3 denominator.

### Coverage and variance ratios

Each cell below reports a percentage range over **four** model and horizon settings at $N=512$. The ratio is the mean fitted variance divided by $N$ times the sample variance of the unscaled report.

| Endpoint and contrast | G3 coverage | Anchor coverage | G3 ratio | Anchor ratio |
|---|---:|---:|---:|---:|
| Fixed evidence | 94.0–95.4 | 94.4–95.4 | 0.972–1.020 | 1.039–1.062 |
| Strict evidence | 94.0–95.2 | 94.2–95.2 | 0.972–1.020 | 1.044–1.062 |
| Fixed sine | 94.0–95.8 | 94.8–97.2 | 0.987–1.038 | 1.042–1.203 |
| Strict sine | 94.0–95.6 | 94.8–97.2 | 0.983–1.042 | 1.039–1.203 |
| Fixed cosine | 93.6–95.2 | 94.8–97.0 | 0.975–1.024 | 1.027–1.504 |
| Strict cosine | 93.6–95.2 | 94.2–97.0 | 0.975–1.028 | 1.027–1.504 |
| Fixed difference | 94.0–95.2 | 94.6–97.4 | 0.956–1.044 | 1.027–1.293 |
| Strict difference | 94.0–95.2 | 94.6–97.4 | 0.956–1.041 | 1.027–1.293 |

![Differences in strict coverage and fitted-to-empirical variance ratios by model, horizon and population](genealogy_calibration.svg)

The error bars use 1.96 times the sample standard deviation of the paired coverage indicators' difference divided by $\sqrt{500}$. These are pointwise Monte Carlo intervals. For G5 at $H=4,N=512$, strict G3 contrast coverage was 94.6% against 97.4% with anchors, a difference of $-2.8\pm0.9$ percentage points (one paired standard error). The corresponding variance ratios were 0.973 and 1.293. At $N=32$ the same comparison gave 91.0% and 94.6%, with ratios 0.936 and 1.726.

**Off-diagonal example.** For G5, $H=1,N=512$ at the strict stop, the empirical sine/cosine covariance was $-0.1833$, G3 averaged $-0.1831$ and anchors $-0.2063$. The Monte Carlo errors of the two fit-minus-empirical gaps were 0.0208 and 0.0213. At $H=4$ those entries were $-0.1482$, $-0.1355$ and $-0.1927$, with errors 0.0159 and 0.0166. [All entries](genealogy_covariance.csv) include evidence cross terms. Gap errors use the across-run variation in the fit minus the scaled, sample-centred cross product, including the sample divisor correction. Fit standard deviations and RMSE against the empirical target are descriptive since the target is itself estimated.

**Replay cost.** [Per-process CPU times](genealogy_timing.csv) include likelihood and mark evaluation, point estimates and covariance. Order alternates by replicate. At $N=512$, median strict-stop G3 times were 2.43 and 2.74 ms at $H=1$ for G0 and G5, against 6.73 and 7.82 ms with anchors. At $H=4$ the pairs were 6.43 versus 21.53 and 6.72 versus 22.61 ms. Ratios depend on this implementation and machine. The separate diagnostic pass scans the cloud at each event for ties, midranks and largest families and costs $O(Nk)$. It and simulation are excluded from the fit timings.

### Capped likelihood reports

On the 3,000 baseline trajectories with $H=1$, use the fixed likelihood level of true superlevel mass $a=e^{-0.5}$, cap $N$ and mark $L$. The deterministic targets are $0.5,a,\mu_{0.5}L,a\mu_{0.5}L$. The [Gaussian disk quadrature](coverage.py) supplies the level and marked mass. Both misses at the cap occurred in G5 at $N=32$. G2 gave a nonpositive clock and survival fit on one G0 run at $N=32$. The comparison includes all three cases. G2 and G3 conditional-mean scores coincide algebraically.

At $N=512$ the G3 coverage ranges across G0 and G5 were 92.8–94.2% for time, 92.2–93.8% for survival, 93.8–97.0% for the conditional mean and 93.4–94.8% for marked mass. These are separate from the uncapped evidence stop. The `comparator` field in both tables is `g2` for capped rows and `anchor` for the posterior study.

## Held-out warnings

The first 250 replicates in each baseline cell set empirical thresholds. We flagged values strictly beyond the appropriate training decile and retained all ties at the boundary as quiet. We used the upper tail for largest variance share, largest live share, copies and ties, and the lower tail for effective founders, live founders and jump distance. A zero score sum is a separate warning. No coverage outcomes entered threshold selection. We evaluated on the remaining 250 in each cell. The [warning rows](genealogy_warnings.csv) include thresholds, counts, both conditional coverages, covered alarms and quiet misses. The summary below pools the same 3,000 strict reports for the signed posterior contrast, which missed 194 times.

| Signal | Flagged | Covered among flagged | Covered among quiet | Missed intervals without a flag |
|---|---:|---:|---:|---:|
| Large variance share | 313 | 96.5% | 93.2% | 183 / 194 |
| Low effective founders | 297 | 97.0% | 93.2% | 185 / 194 |
| Few live founders | 224 | 95.5% | 93.4% | 184 / 194 |
| Many exact copies | 348 | 94.0% | 93.5% | 173 / 194 |
| Uniform-parent audit | 75 | 97.3% | 93.4% | 192 / 194 |

The largest variance share is $\max_a p_a$ for $p_a=s_a^2/\sum_b s_b^2$, and the effective count is $1/\sum_a p_a^2$. They depend on the chosen contrast. [Lean's concentration bound](../ParticleG3Concentration.lean) concerns fixed contrasts of capped threshold and completed-total reports with positive limiting variance. The numerical posterior and uncapped checks go beyond that scope. High concentration did not enrich misses in this pooled screen. This cannot certify coverage on a new run.

**Parent audit.** After deletion select the largest surviving family, breaking ties by smallest founder index. For its share $p$ and seed indicator $I$, multiply each wealth by $1+\lambda(I-p)$ and average four wealths with equal weights, $\lambda\in\{-0.9,-0.5,0.5,0.9\}$. Start at one and flag any crossing of 20. [Lean proves](../ParticleG3Audit.lean) a probability bound of 5% under uniform selection, over the entire run for this one mixture. Empirical cell rates can exceed 5% through sampling error. This check targets the seed law. A well-behaved seed log is compatible with poor coverage.

Each stress uses 250 fresh replicates per model at $N=128$. Thresholds from $H=4,T=4$ remain fixed. Forcing a uniform member of the largest surviving family on 5% of draws triggered the matching audit on 385/500 strict runs. This alternative deliberately targets that group. With $T=1$ it fired on 15/500. With $T=4,H=8$ it fired on 25/500. The low-founder alarm fired on 467 and 500 runs in the latter two settings. The copy alarm fired on all 500 in both. The signed contrast still covered 95.2% and 96.2% respectively. A change of horizon or walk length can move these diagnostics even with correct sampling. The archive retains the live profile at reset indices $\lfloor jk/4\rfloor$, $j=0,1,2,3$, movement, copies, ties, mean insertion midrank and parent–child distance. These are diagnostic fractions of the observed index. The [split experiment](../research/particle-landscape/rates-and-diagnostics.md) uses its own deterministic time grid.

### When the wrong group looks healthy

We added an independent [likelihood-biased stress](genealogy_bias.py) after the first screen. The family audit had been tested against its own alternative. Here a fraction of draws are forced into the better half of survivors by likelihood, including all ties at the median. We added a second predictable test for that group using its actual share and equal weights for $\lambda=\pm0.2,\pm0.4$. The threshold 20 applies **separately** to each test. A rule flagging either test would need its own error budget.

| Forced fraction | Strict evidence coverage | Family flags | Better-half flags | Misses without family flag | Misses without better-half flag |
|---|---:|---:|---:|---:|---:|
| 0 | 480 / 500 | 22 | 14 | 18 / 20 | 18 / 20 |
| 0.20 | 461 / 500 | 31 | 484 | 33 / 39 | 2 / 39 |
| 0.60 | 398 / 500 | 46 | 500 | 92 / 102 | 0 / 102 |

These [fresh runs](genealogy_bias.csv) use $H=4,N=128,T=4$ and 250 replicates per model and fraction. Fractions use independent streams, so their coverage differences are unpaired. The 60% stress was added after seeing the 20% result. It demonstrates a failure of the sampler under deliberate bias. Most flagged runs still covered. Test choice matters, and neither test certifies coverage or absence of an unseen mode.

## Separating the G3 errors

For G0 at $H=1$, the prior likelihood is uniform and $\mu_{j/N}L=1-v_j/2$. The [rate study](genealogy_rate.py) uses 2,000 trajectories at each of four populations. It reuses the first 500 baseline seeds where the grids overlap. At $k=N$ the terminal tail vanishes in [`totalScore_sub_path`](../ParticleG3TotalTerminal.lean). The latent founder score starts at $L_a-1/2$ and adds
$$
v_j\left[e_p(L_{\rm birth}-m_j)-
\frac{F^-(L)-m_j n^-}{N-1}\right],
\qquad m_j=1-v_j/2.
$$
Let $A$ be its Gram entry. In $A_0$ substitute only the initial empirical mean. In $B$ also substitute the pre-birth survivor means for $m_j$. Let $C$ be the exact recorded G3 entry. The [one-step identity](../ParticleG3TotalStep.lean) separates $B-A$ (empirical centring) from $C-B$ (exact width). These are successive changes to a quadratic statistic. Their sizes depend on the order of substitution, so the centring and width interaction enters $C-B$. The component RMSEs do not add.

For the limiting variance $V$ we used radial midpoint quadrature. On the active set the backward response satisfies $dw/d\log r=P_r w$ by [the tail equation](../ParticleG3Response.lean). Its value at the terminal mass is $e^{-1}L$. Each previously inactive rank $z$ joins at $r=z$ with value $zL(z)$. Integrate the conditional variance and add the initial variance. At 128, 256, 512 and 1,024 cells the results were 0.07669199, 0.07669608, 0.07669710 and 0.07669736. The last grid's maximum constrained-mean discrepancy was $5.1\times10^{-7}$. We use its variance as a numerical reference, without a certified quadrature error.

| $N$ | RMSE of $A-V$ | RMSE of $B-A$ | RMSE of $C-B$ | $\sqrt N$ RMSE of $C-V$ | Empirical $N\operatorname{Var}(\widehat Z)-V$ ± MC error |
|---:|---:|---:|---:|---:|---:|
| 32 | 0.015995 | 0.006930 | 0.000867 | 0.0888 | −0.00180 ± 0.00230 |
| 128 | 0.008072 | 0.001922 | 0.000208 | 0.0911 | 0.00182 ± 0.00245 |
| 512 | 0.003992 | 0.000500 | 0.000051 | 0.0903 | −0.00180 ± 0.00238 |
| 2,048 | 0.002033 | 0.000124 | 0.000013 | 0.0919 | 0.00098 ± 0.00247 |

**Which substitution changes the mean fit?** The table gives $N$ times each mean difference with one paired Monte Carlo standard error, retaining an extra digit for the smallest standard error. We reran the same 8,000 trajectories to add $A_0$ and checked that the original four columns were identical in every row.

| $N$ | Initial $N(A_0-A)$ | Survivor $N(B-A_0)$ | Width $N(C-B)$ |
|---:|---:|---:|---:|
| 32 | −0.0582 ± 0.0024 | −0.0083 ± 0.0030 | −0.0241 ± 0.0003 |
| 128 | −0.0604 ± 0.0025 | −0.0141 ± 0.0034 | −0.0256 ± 0.0002 |
| 512 | −0.0565 ± 0.0024 | −0.0090 ± 0.0037 | −0.0257 ± 0.0001 |
| 2,048 | −0.0592 ± 0.0025 | −0.0143 ± 0.0036 | −0.0259 ± 0.00004 |

The initial substitution accounted for most of the average centring change. The eventwise substitution varied more across runs. At $N=2048$ the RMSEs times $N$ were 0.127 and 0.161 respectively. The full error looks consistent with root-$N$ fluctuation here. The centring and width differences look closer to $1/N$. The row-variance gap is smaller than one estimated Monte Carlo error in each cell. These data cannot resolve its rate. [Bias, standard deviation and RMSE by component](genealogy_rate.csv) · [Per-run evidence and three fits](genealogy_rate_runs.npz). The [Lean mean-substitution rate](../ParticleG1Rate.lean) covers G1. Overall G1, G3 and G4 rates remain open.

## Reproduction

From the project root, with NumPy, SciPy and Matplotlib for the figures, run the following. The [main archive](genealogy_runs.npz) uses row order `model, H, N, scenario, rep` as identifiers. Endpoint axis 0 is fixed and 1 is strict. Score covariance columns are evidence, sine, cosine. The fourth contrast is sine minus cosine. The separate hit arrays use time, survival, conditional likelihood and unnormalised likelihood. The rate archive has one array per $N$ with columns $\widehat Z,A,A_0,B,C$.

~~~sh
export OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 OMP_NUM_THREADS=1
python3 -m unittest discover -s numerical
python3 -m numerical.genealogy_study
python3 -m numerical.genealogy_summary
python3 -m numerical.genealogy_bias
python3 -m numerical.genealogy_rate
python3 -m numerical.genealogy_figures
~~~

Use `python3 -m numerical.genealogy_summary` and `python3 -m numerical.genealogy_rate --summarize` to recompute the tables from the archives. The study's master seed is 20261213. Baseline stream keys are [master, model index, horizon, population, replicate]. Stress keys append 1, 2 and 3 for biased families, short walks and longer horizons. The independent better-half experiment appends 4, 5 or 6 in order of increasing bias. Timings vary on rerun.
