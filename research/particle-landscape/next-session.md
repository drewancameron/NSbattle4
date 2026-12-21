# Lean handoff after the particle review

[Research map](README.md) · [Public examples](CheckExtensions.lean) · [Original inputs](CheckInputs.lean) · [Estimator and proof](inference.md)

**Import `ParticleExtensions` and open `ParticleReview`.** Lean now proves [all three original propositions](../../ParticleReports.lean). Use [`hitComparison`](../../ParticleHitComparison.lean), [`totalComparison`](../../ParticleTotal.lean) and [`clockFitConsistency`](../../ParticleFamilyLimit.lean). [`genealogicalCovariance`](../../ParticleGenealogy.lean) gives the full two-time estimate for bounded Borel marks. [`genealogicalInference`](../../ParticleGenealogicalInference.lean) estimates the threshold covariance on the same run and gives standard-normal pivots. For a positive semidefinite matrix covering both thresholds and totals, use [`jointGenealogicalInference`](../../ParticleG3Inference.lean).

**Restart prompt**

> Continue [goal 4, target A step 2](adaptation.md#proof-obligations-in-dependency-order) on the new clipped Gaussian and oracle rows. Import `ParticleExtensions` and open `ParticleReview`. Read [the verified scope](#deterministic-scaling-and-the-adaptive-birth-law) first. Start parallel Astra writers on the proposal density envelope, the historical domination and concentration recursion, and the matrix parameter brackets. Use independent Claude Opus 5.5 reviews of compiled results. Run the full build and both axiom audits, then update memory. Leave the separate `computo/` draft alone.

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

## E2 and the mirror window

[`rareThreshold_limit`](../../ParticleE2.lean) proves [E2](efficiency.md#e2-the-exact-rare-threshold-coefficient-for-fixed-gaussian-moves) from the original smooth model with fixed Gaussian covariance and fixed $T\ge1$. At the unique point $x$ with $M.V(x)=0$, the coefficient `rareCoefficient M x` lies in $(0,2)$. It includes $D(0)$ as well as the integrated birth contribution. The [fixed-level population limits](../../ParticleE2Population.lean) precede $b\to\infty$. Use `rareClock_iterated` for the post-replacement current log clock, `rareHit_iterated` for capped strict clearance and `rareSurvival_iterated` for relative variance of the capped product estimate. The cap $H(b)>b$ stays fixed across rows. There is no uniform claim for $b_N$ or $T_N$.

The [proposal bound](../../ParticleE2Volume.lean), [positive accepted-path remainder](../../ParticleE2Acceptance.lean) and [holding comparison](../../ParticleE2Comparison.lean) yield [`rareClock_comparison`](../../ParticleE2Variance.lean), uniform in every seed and $0\le s\le b$ for $b\ge1$. [Terminal contraction](../../ParticleE2Integral.lean) and [joint continuity](../../ParticleE2Peak.lean) identify the exponent. [Benchmarks](../../ParticleE2Benchmarks.lean) check the scalar functional. [G0 quadrature](../../numerical/rare_clock.csv) separately checks the full response through $b=16$.

The [shrinking-window experiment](rates-and-diagnostics.md#shrinking-window-at-log-2) covers 90,000 mirror paths across five populations with nine levels per path. Both [scalar formulas](../../ParticleMirrorIntegral.lean) and [the derivative gap](../../ParticleMirrorRight.lean) are checked conditional on the proposed orbit response. The paired $x=0$ versus $x=4$ change on 10,000 fresh runs at $N=65536$ was $0.8015\pm0.0138$, compared with 0.7743 predicted. The residual after subtracting $31/12$ times the observed change in scaled time past clearance was $0.0140\pm0.0074$. The next mathematical step is to realize the reversible rank kernel and prove its orbit response. A local expansion through the random clearance needs separate moment control.

## Deterministic scaling and the adaptive birth law

**[Target B](adaptation.md#target-b-a-quantitative-criterion-for-logarithmic-growth-of-the-clock-variance) is proved for $B_s=\sigma^2 e^{-2s/d}I$, $\sigma>0$.** [`scaleClock_covariance` and `scaleClock_excess`](../../ParticleScaleBand.lean) give the initial-plus-integrated variance and the parent–child form for a measurable family of reversible schedules. The [isotropic theorem](../../ParticleScale.lean) uses constants independent of $T,b$. For every sufficiently large fixed $T$, the liminf and limsup of $V_T(b)/b$ as $b\to\infty$ lie between $1/(1-2d_0^T)>1$ and $1/(1-2(1-\epsilon)^T)$. [Both tend to one](../../ParticleScaleAttempts.lean) as $T\to\infty$ last. For each fixed $T$ sufficiently large scale multipliers force exponential growth. [G0 quadrature](adaptation.md#g0-at-a-deterministic-scale) checks 180 combinations of scale, attempts, level and resolution.

This is a deterministic covariance. The [time-dependent supported response](../../ParticleScaleResponse.lean) has an [ordered equation](../../ParticleScaleEquation.lean) and [unit mean](../../ParticleScaleMean.lean). The [variance comparison](../../ParticleScaleComparison.lean) needs bounds on a quadratic form. For general matrix curves the [minorization](../../ParticleScaleMinorization.lean), [rejection floor](../../ParticleScaleRejection.lean) and [Gaussian square argument](../../ParticleScaleConvolution.lean) must still be extended. No population limit on the new rows is implicit in the deterministic theorem.

**[Target A step 1](adaptation.md#verified-physical-rows) is proved.** [`clippedRule` and `oracleRule`](../../ParticleAdaptive.lean) use the original row law. Use [`AdaptiveRule.condExp_birth_history`](../../ParticleAdaptiveBirth.lean) for a bounded Borel test of the deletion history and child. The selected schedule may depend on row, index, pre-birth cloud and fresh order. The fit at birth $k+1$ uses $s=k/N$ and all $N-1$ survivors including ties, with their own mean and covariance divisor $N-1$. It is frozen before drawing the parent. [`clippedBirth_predict`](../../ParticleAdaptive.lean) averages this walk over the survivor labels. Both clipped fits are positive definite and lie between $ce^{-2H/d}I$ and $CI$ through $\lfloor NH\rfloor$. Equal bounds give identical paths. [The quadratic fluid discrepancy](../../ParticleAdaptiveCancellation.lean) is only one part of step 4.

## Next goals

**4. [Live adaptation](adaptation.md#proof-obligations-in-dependency-order).** Start from `clippedMatrix_horizon`. For $m=c e^{-2H/d}$ dominate each increment density by $(C/m)^{d/2}$ times the $CI$ density and iterate a positive envelope through all $T$ attempts. Extend [record domination](../../RefreshDomination.lean) and [concentration](../../RefreshConcentration.lean) on these rows. Give each [bracket letter](../../RefreshWordBrackets.lean) a separate covariance parameter, with a deterministic compact net and the one-sided mass approximation. Obtain the source bound and fourth moments before using consistency of the unbounded fit. Then prove the empirical prediction comparison and the fixed-horizon record CLT. A strict-cut limit, a clock companion and inversion are separate milestones.

### Later priorities

| Order | Goal | First step or limitation |
|---|---|---|
| 5 | [Counterexamples](splitting.md) | Identify the below-Poisson reflection kernel and orbit response, then address the $N=2$ prior-redraw survival bias. |
| 6 | [A2–A3](thresholds.md), [T2](totals.md), [scheduled companions](../../RefreshConclusion.lean#L55) | Complete path limits, native covariance, live, mass and clock comparisons, and stopping. Uncapped threshold times require care because a pure-copy schedule can miss forever. |
| 7 | [Batched deaths](splitting.md#c-a-batch-theorem-and-the-clock-to-use) | Start with two victims and a frozen survivor pool. Check the batch clock and centring. |
| 8 | [Plateaus, mode loss and shrinking tolerances](boundaries.md) | Specify persistent ranks for plateaus. Treat shrinking masses and growing horizons separately from fixed-region occupancy. |
| 9 | [Moderate deviations](../../PARTICLE_SYSTEMS_LITERATURE_REVIEW.md#tail-probabilities-beyond-the-central-limit-theorem) | Begin at a fixed interior level. Fixed moments alone do not control errors on the proposed exponential scale. |

The full G1, G3 and G4 rates remain open. [F1](branching.md) is an optional independent comparison.

## Recheck from the project root

**21 December 2026, through deterministic scaling and the adaptive birth law.** The default build passed 4,699 jobs. The public import check verified 1,182 declarations. The compiled audit covered 9,722 declarations from 668 local modules, including 2,319 declarations from 194 particle modules. Both checks found only `propext`, `Classical.choice` and `Quot.sound`. All 29 Python tests passed. Three parallel Astra proof writers contributed. Independent Claude Opus 5.5 readings covered all 31 new Lean modules and the numerical study. [Proof record](../../PROOF_PLAN.md#verification-of-the-particle-extensions) · [G0 scaling](adaptation.md#g0-at-a-deterministic-scale) · [E2 check](efficiency.md#checks-on-the-coefficient) · [Mirror data](rates-and-diagnostics.md#shrinking-window-at-log-2)

The source inventory uses Python 3.11 or later. The two Lean checks can also be run individually. The numerical tests use NumPy and SciPy.

~~~sh
lake build
lake env lean research/particle-landscape/CheckExtensions.lean
python3 research/particle-landscape/check_exports.py
lake env lean research/particle-landscape/AuditExtensions.lean
python3 -m unittest discover -s numerical
python3 -B research/particle-landscape/split_window.py
python3 -m numerical.rare_clock
python3 -m numerical.scale_clock
~~~
