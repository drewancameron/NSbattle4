# Lean handoff after the particle review

[Research map](README.md) · [Public examples](CheckExtensions.lean) · [Original inputs](CheckInputs.lean) · [Estimator and proof](inference.md)

**Import `ParticleExtensions` and open `ParticleReview`.** Lean now proves [all three original propositions](../../ParticleReports.lean). Use [`hitComparison`](../../ParticleHitComparison.lean), [`totalComparison`](../../ParticleTotal.lean) and [`clockFitConsistency`](../../ParticleFamilyLimit.lean). [`genealogicalCovariance`](../../ParticleGenealogy.lean) gives the full two-time estimate for bounded Borel marks. [`genealogicalInference`](../../ParticleGenealogicalInference.lean) estimates the threshold covariance on the same run and gives standard-normal pivots. For a positive semidefinite matrix covering both thresholds and totals, use [`jointGenealogicalInference`](../../ParticleG3Inference.lean).

**Restart prompt**

> Continue with [E2](#next-goals). Import `ParticleExtensions` and open `ParticleReview`. Use parallel Astra proof writers on separate modules and independent Claude Opus 5.5 reviews of compiled results. For the original fixed Gaussian proposal split off the all-rejection part of the kernel, bound paths whose last acceptance lands in the terminal set, and control the resulting backward response error. Take the population limit first. Follow the proof plan and update this handoff.

## What is proved

On the original smooth model fix a finite ordered schedule of prior-reversible Borel proposals, a horizon $H\ge0$ and any finite list of [reports](../../ParticleJoint.lean). Each mark is bounded Borel. Entries can repeat and the covariance can be singular. The [public example](CheckExtensions.lean) builds all four threshold coordinates, a total and a record at $H$, and a repeated probability.

| Constructor | Domain and convention | Proof |
|---|---|---|
| `Report.record` | $0\le t\le H$, with interpolation of births | [Fixed Borel comparison](../../RefreshComparison.lean) |
| `Report.threshold` | $0\le b<H$. Indices 0–3 select clearing time, product survival, conditional mean and unnormalised marked mass. | [Exact count](../../ParticleHit.lean) · [Uniform comparison](../../ParticleHitComparison.lean) · [All integer moments](../../ParticleHitMoments.lean) |
| `Report.total` | $0\le t\le H$, exact exponential deletion widths and the live mean after the last completed event | [Shell cancellation](../../ParticleTotalPhysical.lean) · [Response interchange](../../ParticleResponseInterchange.lean) · [Moments](../../ParticleTotalMoments.lean) |

All coordinates use the same physical run. The [signed covariance expansion](../../ParticleCovariance.lean) applies the two test coefficients in both slots. Every mixed moment of the centred root-$N$ errors converges, the scaled bias vanishes and $N$ times the original covariance converges. [`hitSuccess`](../../ParticleSuccess.lean) includes success exactly at the cap. The probability of any miss on $[0,B]$, $0\le B<H$, is $O(N^{-p/2})$ for every positive integer $p$. The threshold comparison takes the supremum before the row norm. The total comparison is at each deterministic endpoint.

[The actual clearance and survival covariances](../../ParticleClearance.lean) converge after multiplication by $N$. [The E1 identity](../../ParticleExcess.lean) holds for bounded Borel marks and ordered observation times. The clock case gives the earlier time plus the integral of both ordered parent–child covariances. The correction has no general sign in this result. [The raw family target](../../ParticleGramTarget.lean) holds in both time orders.

## Reading the proved family estimator

For each initial label $a$, let $F_{a,t}(f)$ sum $f$ over its live descendants after $k_t=\lfloor Nt\rfloor$ events. Keep extinct families with value zero. On every birth set the victim slot's family to the pre-event family of the chosen survivor, even when the child moves. [The full proof](genealogy.md#proof-of-g1-by-a-family-record-recursion) uses the completed history and fresh order before the parent draw. At fixed $t,u\ge0$ the [raw Gram law in mean](../../ParticleFamilyLimit.lean) is
$$
 \frac1N\sum_a F_{a,t}(f)F_{a,u}(g)
 \longrightarrow K(t,f;u,g)+(1+\min(t,u))\mu_t(f)\mu_u(g).
$$
Taking $f=g=1$ and $t=u$ gives `familyGramLLN S hrev`. The [clock fit](../../ParticleClockFit.lean) subtracts $1+k_t/N$ from the mean squared family count. The [uniform reduction](../../ParticleClockUniform.lean) proves `ClockFitConsistency S`. Its target is the unit-cut covariance, also the limiting scaled variance of the capped strict clearance time when the cap exceeds $t$. The scheduled deterministic-time log-clock companions remain separate.

| Public theorem | What it gives |
|---|---|
| [`genealogicalCovariance_pair` and `genealogicalCovariance`](../../ParticleGenealogy.lean) | Raw and fitted versions in row $L^2$ of the supremum over both times in $[0,H]$. A finite-list maximum, including repeats and the empty list, is inside the expectation. The fitted correction uses $1+\min(t,u)$ and both observed live means. |
| [`likelihoodHit_eq` and `fittedThresholdCov_fromLog`](../../ParticleThresholdLog.lean) | For supplied likelihood levels, count deletions at or below each level up to the cap. Save the family counts, marked sums and live mean at each such index. `thresholdCovFromLog` uses those arrays, report kinds and indices. `likelihoodCovFit_matrix` assumes the true prior mass above each level exceeds $e^{-H}$. The array calculation does not need this mass. |
| [`fittedThresholdCov_matrix`](../../ParticleGenealogicalInference.lean) | The maximum absolute entry error vanishes in row $L^2$ against both the limiting covariance and $N$ times the actual covariance of the capped threshold statistics. |
| [`fittedThresholdContrast_ratio` and `fittedThresholdPivot_standardNormal`](../../ParticleThresholdPivot.lean) | For positive limiting contrast variance, divide the fitted variance by $N$ for the ratio and use its square root for the standard error. The pivot is zero at a nonpositive fit. |
| [`fittedThresholdCov_means_posSemidef`](../../ParticleFamilyCentered.lean) | Conditional means form a positive semidefinite block on every row. The full corrected estimate is symmetric and may be indefinite. |

## G3 is proved

[The proof and estimator formulas](inference.md) use one score per initial family for each mark and observation time. Keep the seed label even when a proposal succeeds. Before the birth average over all $N-1$ survivors, including ties. Add [the centred seed increment](../../ParticleG3Seed.lean) to a vector starting at one in every coordinate. For a [completed total](../../ParticleG3Total.lean) subtract the initial empirical mean and the sum of the survivor means times the exact unit-mass increments. Constant marks give exactly zero. [The time-zero Gram](../../ParticleG3Completed.lean) is the empirical covariance with divisor $N$ for either kind of observation.

| Public result | Scope |
|---|---|
| [`jointGenealogicalCovariance`](../../ParticleG3Covariance.lean) | Any fixed prior-reversible schedule and finite list of `G3Kind.cut` and `G3Kind.total` with bounded Borel marks. Pathwise positive semidefiniteness and row $L^2$ of the full time-square supremum of the maximum absolute error. |
| [`g3Covariance_matrix`](../../ParticleG3Ordinary.lean) | Deterministic times in $[0,H]$. Each cut is the record on that time’s strict-cut test. Joint CLT and maximum-entry row $L^2$ against the limit and $N$ times actual covariance. |
| [`jointGenealogicalInference`](../../ParticleG3Inference.lean) | Mix all four capped strict reports at $0\le b<H$ and completed totals at $0\le t\le H$. Exclude `Kind.record`. Both matrix limits, pathwise positive semidefiniteness and, for positive limiting contrast variance, a consistent variance ratio and a standard-normal pivot. |
| [`g3ReportCov_fromLog`](../../ParticleG3Log.lean) | `g3CovFromLog` reads threshold snapshots including the accumulated seed control, and total arrays including the accumulated unit-mass correction. Supplied likelihood levels require true masses above $e^{-H}$ in the proof only. |
| [`markedGenealogicalCovariance`](../../ParticleG3Covariance.lean) and [`g3StoppedCov_matrix`](../../ParticleG3Stopped.lean) | Gaussian walk, bounded Borel marks, `markedLimitCov` target. Uniform row $L^2$ on fixed horizons. At the uncapped strict evidence stop, convergence in probability in maximum-entry norm to the covariance formula at the crossing. |
| [`g3CompletedEvidenceVariance_ratio`](../../ParticleG3Completed.lean) and [`g3ReportedEvidenceVariance_ratio`](../../ParticleG3Evidence.lean) | The actual evidence variance is estimated relatively. Evidence and observed-log pivots hold at a fixed horizon including zero and at the uncapped stop for $\delta>0$. |
| [`g3PosteriorCov_posSemidef`](../../ParticleG3PosteriorScore.lean) and [the posterior pivots](../../ParticleG3Posterior.lean) | Gaussian walk, bounded continuous posterior observables. The matrix converges in probability to the limiting posterior covariance at both endpoints. Nonconstancy of the contrast under the prior gives a standard-normal pivot. |

The [total decrement](../../ParticleG3Decrement.lean) includes a subtraction at the parent. [`totalDecrement_linear`](../../ParticleG3Drift.lean) allows any weight measurable after the fresh order but before the seed, bounded by a constant times the historical family size. [The two-slot recursion](../../ParticleG3Recursion.lean) uses the other auxiliary path after its predictable decrement. Terminal observations can then be substituted [inside the product](../../ParticleG3Pair.lean). This order keeps the fitted terminal mean out of the conditioning step.

## G4 and the finite-row checks

[`splitTimeGenealogy_integral`](../../ParticleG4.lean) fixes $t\ge0$ and two signed bounded Borel marks. Give each slot in the actual live cloud a unique label after $b=\lfloor Nl\rfloor$ events. Let births inherit the seed label for events $b<j\le\lfloor Nt\rfloor$. At the terminal time, sum the ordered distinct related pairs with weight $1/(N-1)$. The expected squared supremum of the error from the integral of both ordered split products tends to zero, with the supremum over $0\le l\le t$ **inside** the expectation. [The proof](pairs.md#proof-in-lean) uses the dependent live cloud, a shorter historical record and the full record's count bound. The result includes $l=0$ and the exact zero at $l=t$.

| Result | Interpretation |
|---|---|
| [`splitProfile_uniform`](../../ParticleG4Profile.lean) and [`splitProfileLimit_survival`](../../ParticleG4Shape.lean) | With unit marks and $t>0$ divide by the observed full-interval count. Its scaled limit is $t+K_t(1,1)$. The probability of a zero denominator tends to zero. The limiting survival curve is continuous, antitone and runs from one to zero. |
| [Different founders](pairs.md#what-survives-after-conditioning-on-different-families) | Condition across the row and the uniform pair. The scaled covariance vanishes at capped strict clearance for bounded Borel marks. At deterministic time it is the live-mean covariance limit, when this exists, less the centred cut covariance. At positive deterministic times [the Gaussian correction](../../ParticleG4DifferentGaussian.lean) has rank at most two on base marks. |
| [G1 mean substitution](../../ParticleG1Rate.lean) | Uniform row $L^2$ error at most $C/\sqrt N$ on both times for a given pair of bounded Borel marks. The constant works for all pairs with the same envelopes. |
| [Founder concentration](../../ParticleG3Concentration.lean) | For a fixed contrast of capped threshold reports and completed totals with positive limiting variance, the probability of zero fit tends to zero and the sum of squared variance shares is $O_p(1/N)$. |
| [Parent audit](../../ParticleG3Audit.lean) | Use scores in $[0,1]$ and bets in $[-1,1]$ chosen after the order and before the seed. Under the uniform parent law the probability that a fixed mixture ever reaches $a>0$ is at most $1/a$. |
| [M1](../../ParticleOccupancy.lean) | If the limiting live mass of a fixed Borel region stays above a constant $c>0$, the probability of falling to $b<c$ at any completed index through $\lfloor NH\rfloor$ is $O(N^{-p/2})$ for each positive integer $p$. This includes extinction and gives no uniformity for shrinking $c$. |

[The simulator](../../numerical/evidence.py) records the actual parent slot on every birth and the number of accepted moves. [Sparse G3 replay](../../numerical/genealogy.py) agrees with a dense reference. [The paired calibration](../../numerical/GENEALOGY_RESULTS.md) covers 6,000 earlier Gaussian trajectories at both endpoints, 3,000 additional control and stress runs, and a separate 8,000-run G0 error decomposition with partial seed overlap. The dominant-founder warning missed 183 of 194 held-out strict signed-contrast misses. The parent test had power against its matching alternative and could miss a different bias. Keep the unconditional coverage results. Stopped fit moment limits and relative consistency for the actual stopped posterior variance are still open.

## Next goals

**3. [E2, exact rare-threshold coefficient](efficiency.md#e2-the-exact-rare-threshold-coefficient-for-fixed-gaussian-moves).** Start from the checkout containing [G4](../../ParticleG4.lean) and [the G3 calibration](../../numerical/GENEALOGY_RESULTS.md). Confirm that `ParticleExtensions` exports `ParticleReview.splitTimeGenealogy_integral`. Keep the Gaussian covariance and $T\ge1$ fixed. After $N\to\infty$ at each fixed $b$, seek the limit of $e^{-b}V(b)$ as $b\to\infty$. Start three independent modules.

1. Split off the all-rejection path using [the atom formula](../../CopyMultiplicity.lean). Show the rest is a positive subkernel. Bound the chance of a last acceptance in $A_b$ by the sum of $T$ proposal bounds from arbitrary intermediate states using [the spatial envelope](../../SpatialEnvelope.lean).
2. Solve the holding-only equation and propagate the accepted-path forcing through the ordered series. Aim for $0\le w_s-u_s\le CT(b-s)e^{-s}$. Use the constrained-mean identity to pass to second moments.
3. Prove acceptance continuity at the peak, the integrable tail bound and the limit under the contracting terminal law. Keep both the time-zero variance and the integrated variance. Check the coefficient against copying and a one-attempt prior redraw before attempting the Gaussian quadrature.

**Further numerical work.** [The mirror check](rates-and-diagnostics.md#held-out-mirror-check) supports a leading $N^{-1/2}$ correction at $\log 2$ on a held-out population of 16,384. At $0.4$ the grid-adjusted data favour $1/N$ and at $0.625$ neither simple power fits well. Test $t=\log 2-x/\sqrt N$ and retain all within-run bin covariances. The full G1, G3 and G4 rates remain open. [F1](branching.md) is an optional independent comparison.

### Later priorities

| Order | Goal | First step or limitation |
|---|---|---|
| 4 | [Live adaptation](adaptation.md) | Start with deterministic covariance scaling like $e^{-2s/d}I$, then compare the survivor-fitted proposal with its deterministic limit. Establish when clock variance grows logarithmically in inverse mass. |
| 5 | [Counterexamples](splitting.md) | Verify the below-Poisson reflection calculation and the $N=2$ prior-redraw survival bias. |
| 6 | [A2–A3](thresholds.md), [T2](totals.md), [scheduled companions](../../RefreshConclusion.lean#L55) | Complete path limits, native covariance, live, mass and clock comparisons, and stopping. Uncapped threshold times require care because a pure-copy schedule can miss forever. |
| 7 | [Batched deaths](splitting.md#c-a-batch-theorem-and-the-clock-to-use) | Start with two victims and a frozen survivor pool. Check the batch clock and centring. |
| 8 | [Plateaus, mode loss and shrinking tolerances](boundaries.md) | Specify persistent ranks for plateaus. Treat shrinking masses and growing horizons separately from fixed-region occupancy. |
| 9 | [Moderate deviations](../../PARTICLE_SYSTEMS_LITERATURE_REVIEW.md#tail-probabilities-beyond-the-central-limit-theorem) | Begin at a fixed interior level. Fixed moments alone do not control errors on the proposed exponential scale. |

## Recheck from the project root

On 21 December the default build passed 4,654 jobs. The source check verified 900 public declarations through `ParticleExtensions`. The environment audit covered 9,238 declarations across 623 local modules, including 1,835 from 149 particle modules. Both checks found only `propext`, `Classical.choice` and `Quot.sound`. Three parallel Astra writers and 33 independent Claude Opus 5.5 proof readings contributed to this stage. All 22 Python tests passed. [Gaussian reproduction](../../numerical/GENEALOGY_RESULTS.md#reproduction) · [Split counts and regressions](rates-and-diagnostics.md#held-out-mirror-check)

The source inventory uses Python 3.11 or later. The two Lean checks can also be run individually. The numerical tests use NumPy and SciPy.

~~~sh
lake build
lake env lean research/particle-landscape/CheckExtensions.lean
python3 research/particle-landscape/check_exports.py
lake env lean research/particle-landscape/AuditExtensions.lean
python3 -m unittest discover -s numerical
~~~
