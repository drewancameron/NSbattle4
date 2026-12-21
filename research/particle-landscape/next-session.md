# Lean handoff after the particle review

[Research map](README.md) · [Public examples](CheckExtensions.lean) · [Original inputs](CheckInputs.lean) · [Estimator and proof](inference.md)

**Import `ParticleExtensions` and open `ParticleReview`.** Lean now proves [all three original propositions](../../ParticleReports.lean). Use [`hitComparison`](../../ParticleHitComparison.lean), [`totalComparison`](../../ParticleTotal.lean) and [`clockFitConsistency`](../../ParticleFamilyLimit.lean). [`genealogicalCovariance`](../../ParticleGenealogy.lean) gives the full two-time estimate for bounded Borel marks. [`genealogicalInference`](../../ParticleGenealogicalInference.lean) estimates the threshold covariance on the same run and gives standard-normal pivots. For a positive semidefinite matrix covering both thresholds and totals, use [`jointGenealogicalInference`](../../ParticleG3Inference.lean).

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

## Next questions

A natural next proof is [G4](pairs.md), the covariance attributed to ancestry after a specified reset time. The population at reset is already dependent. Check which terms survive the new initial condition before trying to reuse the two-time recursion. The [tagged branching comparison](branching.md) remains independent.

For G3, convergence of the stopped fit in probability does not supply stopped fit moment limits or relative consistency for the actual posterior row variance. For numerical work, [the saved run](../../numerical/evidence.py) still needs the seed label. Check a sparse implementation against [the dense pilot](pilot.cpp) before drawing timing or coverage conclusions.

## Separate extensions

[A2–A3](thresholds.md) and [T2](totals.md) include path, native target and uncapped questions beyond the joint law above. A schedule can miss forever. The [full scheduled physical companions](../../RefreshConclusion.lean) remain open. For rare thresholds, [E2](efficiency.md) still needs a bound on the contribution from accepted moves.

## Recheck from the project root

On 21 December the default build passed all 4,619 jobs. The source check verified 706 public declarations through `ParticleExtensions`. The environment audit covered 8,852 declarations across 588 local modules, including 1,449 from 114 particle modules. Both checks found only `propext`, `Classical.choice` and `Quot.sound`.

The source inventory uses Python 3.11 or later. The two Lean checks can also be run individually.

~~~sh
lake build
lake env lean research/particle-landscape/CheckExtensions.lean
python3 research/particle-landscape/check_exports.py
lake env lean research/particle-landscape/AuditExtensions.lean
~~~
