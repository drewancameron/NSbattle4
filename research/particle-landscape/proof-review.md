# Proof goals and recommended order

**28 December 2026** · [Lean handoff](next-session.md#next-goals) · [Endpoint derivation](endpoint-plan.md) · [Moment examples](moment-review.md) · [Horizon test](horizon-review.md)

**[The adaptive joint CLT is proved](adaptive-joint.md).** [`adaptiveGeneralJointCLT M κ F H hκ hH`](../../ParticleAdaptiveJoint.lean#L68) gives one continuous Gaussian law for the fitted rule and its oracle. The [proof of the exact target](AdaptiveJointTargets.lean#L257) covers all original live tests, records, cuts, masses, clocks and exact evidence, both path topologies, all moments, actual covariance and the uncapped fixed-tolerance evidence CLT. [Public examples](CheckExtensions.lean#L3624) · [Verification](adaptive-joint.md#completion-checks)

**[Time inference at every shrinking rate](time-fit.md) · [Public calls](CheckExtensions.lean#L3491).** All [six statements](TimeClosure.lean#L125) are proved. For $d\ge4b$ and every deterministic $\delta_N>0$ tending to zero, [`TimeClosure.upper`](../../ParticleTimeClosureDefs.lean) uses $N^{2b/d-1/2}\sqrt{\widehat W}$ as the Gaussian coefficient. A zero pilot gives rank coefficient one in this fitted law because `Real.log 0 = 0`. The earlier `meshTimeUpper` sets this coefficient to zero for $d>4b$. Keep the exact positive crossing, the sign $t_N-K/N$, the original first strict hit after replacement and all tied survivors.

**[Nine goal 8 results proved](next-proofs.md) · [Exact public checks](NextTargets.lean#L97).** Above the mesh the [joint projections](../../ParticleBandProjectedCuts.lean) of proportional deficits and corrected evidence give [time laws and moments](../../ParticleTimeBandEndpoint.lean) at and above $d=4b$. The [live layers](../../ParticleBandLayerMoments.lean) have actual second moments, and the [absence formula](../../ParticleBandAbsence.lean) is uniform over deterministic Borel sets. At a positive mesh ratio the [critical corrected pivot](../../ParticleTimePilotPivot.lean) uses a recorded live minimum. The [ridge family](../../ParticleTimeTrapClearance.lean) has infinite positive moments for fixed-level clearance on every row. [Remaining questions](next-session.md#next-goals)

**The [population mesh law](../../ParticleMeshLaw.lean) is proved.** At $d=4b$ the Gaussian contribution from corrected evidence survives independently of the rank term. Above this dimension only the rank term survives. The [finite cube description](endpoint-plan.md#deterministic-description-of-the-rank-law) characterizes the distribution. The [moving-set and time criteria](occupancy-review.md) are proved at their stated scales. The [positive mesh moments](time-travel.md) hold under `Model` alone. Below the mesh, [`PriorLogTail` suffices](time-moments.md) and the [ridge example](time-ridge.md) shows how the answer can change with the tolerance regime.

| Status | Work | Result or target | Use |
|---|---|---|---|
| **Proved** | [Full adaptive joint CLT](adaptive-joint.md) | One common law for both algorithms with all original conclusions | [Public examples](CheckExtensions.lean#L3624) and [proof of the exact target](AdaptiveJointTargets.lean#L257). |
| Proved | [Strict stop and ranks](endpoint-plan.md#exact-bridge-between-ranks-and-totals) | Exact count identity and expansion (1) with the empirical rank moment | Fix the sign, centre and event index. |
| Proved | [One rare cut](endpoint-plan.md#rare-births-on-a-fixed-prefix) | Integrated conditional birth error (2), discounted tail (3), scalar Laplace transform | Recover the E2 coefficient from the quadratic expansion. |
| Proved | [Joint law](endpoint-plan.md#a-bounded-transform-and-the-joint-gaussian-coordinate) | Finite rank intervals and the Gaussian evidence coordinate on the same row | Identify the time distribution including the critical dimension. |
| Proved | [Moving sets](occupancy-review.md) | Uniform clearance from a prefix and a sharp presence criterion | Apply at bounded $N\delta_N$. |
| Proved | [Below the mesh](occupancy-review.md#the-finer-law-below-the-mesh) | Exponential maximum, live rank concentration and the independent Gaussian evidence term | Apply the finite or inverse ratio law to the exact crossing. |
| Proved | [Above the mesh](band-review.md) | Tightness at the exact crossing and exponential bounds for moving sets | Use the two strict cuts and compare visits with live absence. |
| Proved | [Inside the band](band-review.md#inside-the-band) | Gaussian limit with the E2 variance for the strict-total deficit and cutoff | Use the prefix approximation for thin strips. |
| Proved | [One Gaussian draw](band-review.md#one-gaussian-draw-for-the-whole-band) | Joint convergence of the maximum, deficits and live layers | Recenter at the observed maximum to control ties. |
| Proved | [Stopped second moments](band-review.md#actual-second-moments-at-the-strict-hit) | Actual means, variances, quadratic agreement and cross moments of the maximum and deficits | Control all completed indices before inverting the strict comparison. |
| Proved under `PriorLogTail` | [Actual stopping-time moments](time-moments.md) | Scaled bias, mean squared error and variance at and below the mesh | See the [positive mesh proof](time-travel.md) for arbitrary priors. |
| Proved | [Time moments without a positive log moment](time-ridge.md) | All positive moments on each row for every model. One family has divergent variance below the mesh and convergence at positive mesh ratios | See the stronger [positive mesh estimates](time-volume.md). |
| Proved | [Remote record criterion](time-volume.md#the-remote-record-criterion) | The first two time moments converge at positive mesh ratios under `MeshTimeTail` | The [anisotropic example](time-energy.md#an-energy-for-just-one-coordinate) is now covered outside these tests. |
| Proved | [Prior energy and stopping-time moments](time-energy.md) | Every potential in `Model` works for Gaussian priors and more generally for convex prior energies with a superlinear power lower bound | The [radius criterion](time-energy.md#the-radius-criterion-for-arbitrary-priors) applies to arbitrary priors. |
| Proved in Lean under `Model` alone | [Time moments at positive mesh ratios](time-travel.md) | [Weak law and moments](../../ParticleTimeModelEndpoint.lean) in every dimension. [Uniform integrability](../../ParticleTimeModelEvents.lean) when the ratio stays bounded away from zero and the tolerance shrinks. | [Travel bound](../../ParticleTimeTravelBound.lean) and [deterministic separation](time-separation.md) proved. The [critical corrected pivot](../../ParticleTimePilotPivot.lean) is proved. |
| Proved | [Above-mesh time and moving sets](next-proofs.md) | Proportional cuts with evidence, time laws and moments, layer moments and uniform live absence | Keep the exact crossing throughout. |
| Proved | [Clearance moments](../../ParticleTimeTrapClearance.lean) | Fixed-level clearance can lack every positive moment on every row | Separate this count from evidence stopping. |
| Proved | [Uncorrected time fits](time-fit.md) | Actual bias and variance comparisons, upper-tail pivot and measurable interval | Allow oscillating ratios in a compact positive interval for $d\ge4b$. |
| Proved | [All shrinking rates](time-fit.md#review-of-the-six-proofs) | Simultaneous approximation of the moving time law and asymptotic coverage | Compare actual moments when $N\delta_N$ stays above a positive constant eventually. |
| Proved | [Finite grid bracket](../../ParticleTimeBracket.lean) | Strict upper tail as a lower bound and shifted closed upper tail with a Laplace error | Use [uniform closing width](../../ParticleTimeBracketClose.lean) on compact positive mass ranges. |
| Deferred | [Certified numerical tails](time-fit.md#first-assignments) | Bound the two finite probabilities with verified model inputs | Begin with one mass and one threshold. |
| Independent | [Posterior fit moments](moment-review.md) | Score identity, rare-run bounds and an all-index denominator bound | Test the counterexample and weaker sufficient condition. |
| Before a path rate | [Short intervals](horizon-review.md) | A deterministic upper bound on increases and a two-time variance lower bound | Exclude proposed windows before trying to prove sufficiency. |

## Use the original non-adaptive proof as the benchmark

[`generalJointCLT`](../../Solution.lean) supplies a strong acceptance test. On each fixed $H\ge0$ one Gaussian law gives the physical observations, the raw and polygon limits, path moments, actual bias and covariance limits, and the evidence extension. The uncapped evidence corollary uses a fixed tolerance with crossing strictly before $H$. The equation labels below refer to the NSbattle3 proof notes. The [full observation projection](../../FullObservationProjection.lean) implements the G5 construction reviewed in G6. Use the current [Lean contract](../../Challenge.lean#L824) for the precise observations and weights.

| Original proof step | Reuse | Where a new estimate enters |
|---|---|---|
| G2T event law, [conditional birth](../../MetropolisBirth.lean) | Condition after the fresh deletion order and before the uniform survivor seed. Keep $N=n+2$, all $N-1$ survivors, the physical attempts and every rejection copy. | At rank $a/N$ a generic $O(1/N)$ survivor error per event can change the limit. Separate the exact copy term from the accepted part. |
| G4 shifted trim, [live expansion](../../LiveCompanionExpansion.lean) | Compare the historical and live measures on a strict cut. Shift by the boundary value when it exists. | A clone may have positive limiting fraction at the mesh. Keep the entire tied shell in the exact rank identity. |
| G5.53–55, [width conversion](../../QuadratureComparison.lean), [signed projection](../../ParticleTotalProjection.lean) | Sum by parts with initialization and the post-replacement live remainder. | The auxiliary deletion weight $v_j/N$ differs from $v_{j-1}-v_j$ for $v_j=e^{-j/N}$. A $3B/\sqrt N$ error after root-$N$ scaling suffices for a bounded total. Use exact widths at scale $N$. |
| G5.58–61, [birth characteristic functions](../../BirthCharacteristic.lean) | Keep the initial sample and the innovations in one covariance calculation. Use the test at the right endpoint of each completed birth. | Prove a mixed transform by multiplying the evolving count test into the event calculation. Marginal limits leave the coupling undetermined. |
| G5.63–69, [observation moments](../../Solution.lean) | Bound a fixed prefix, then transfer to physical observations with a separate error estimate. | Constants depend on $H$. For late ranks take $N\to\infty$ at fixed $J$ first, then $J\to\infty$ using discounted tails. |

The fixed-level [moderate deviations](../../ParticleModerateLaw.lean), [batch record criterion](../../ParticleWideSharp.lean), [scheduled paths](../../ParticleJointPath.lean) and [reflection example](../../ParticleMirrorVariance.lean) settle goals 9, 7, 6 and 5 in their stated scopes. Goal 4 gives [raw adaptive records, physical clocks and capped reports](../../ParticleRawVariance.lean). The endpoint proof uses the fixed-horizon results with separate estimates for late events.

## First implementation sequence

The following sequence records the completed fixed-proposal mesh work. The [adaptive proof](adaptive-joint.md) uses a fixed horizon and a fixed positive tolerance.

Use `ParticleExtensions` and `ParticleReview.Shrinking`. Share a single definition $Y_k(a)=N\,\mathrm{gridTotal}_k(1_{\{z<a/N\}})$, with $z$ the prior rank. Let $q_k$ be the live maximum rank after event $k$, $K$ the first strict evidence stop, $Z$ the evidence and $t_N$ the exact fluid crossing.

* **Strict hit.** [The exact bridge](../../ParticleMeshRank.lean), [peak coefficient](../../ParticleMeshHitEllipsoid.lean) and [index substitution](../../ParticleMeshHitLaw.lean) give [expansion (1)](../../ParticleMeshHitResult.lean).
* **Ranks.** [Historical counts](../../ParticleMeshBirthHistory.lean) control the integrated birth error on $[0,J]$. The [discounted noise bound](../../ParticleLateSmallNoise.lean) retains the weight $v_{NJ}$, giving [control of all later indices](../../ParticleMeshTail.lean).
* **Joint law.** [The disjoint interval transform](../../ParticleMeshDisjoint.lean) factors against the evidence characteristic function. The [quadratic expansion](../../ParticleMeshTransform.lean) recovers unit mean and the [E2 coefficient](../../ParticleE2.lean). [Powered rank grids](../../ParticleMeshMomentGrid.lean) give the [rank moment law](../../ParticleMeshRankLaw.lean) and [physical time law](../../ParticleMeshEndpoint.lean).

The [pilot](endpoint-plan.md#numerical-check) used 5,120 trajectories on the original Gaussian simulator. The dependence seen at $N=512$ is compatible with independence in the limit.

## Moving Borel sets

Write $D_N$ for a deterministic Borel set and $L_N=\log(1/\delta_N)$. The target is a live label in $D_N$ **at** $K$. A past visit need not persist. Use the same strict cut throughout each comparison.

**At and below the mesh**, use the [reciprocal-count argument](occupancy-review.md) independently of the distributional proof. Until the cut clears, every label inside is a possible surviving parent. Once two labels are inside, a birth there decreases $1/(\mathrm{count}-1)$ at a rate controlled by the current maximum. The [accumulated cutoff bound](../../ParticleOccupancyAccum.lean) and [joint entry and avoidance argument](../../ParticleOccupancyFill.lean) give one proof over the entire range.

Write $R_N=1+\max(0,\log(1/(N\delta_N)))$. For bounded $N\delta_N$ the [proved scale](../../ParticleOccupancyCutoff.lean) of $q_K$ is $1/(NR_N)$. At $\delta_N=\rho/N$ the [criterion](../../ParticleOccupancyLaw.lean) is
$$
 N\pi(D_N\cap\{z<a/N\})L_N\longrightarrow\infty
 \quad\text{for every fixed }a>0 .
$$
For $\delta_N=N^{-2}$ the [more general test](occupancy-review.md#the-occupancy-criterion) instead requires the set to cover asymptotically all of each fixed scaled peak region, up to vanishing relative volume. The [time and G3 limits below the mesh](occupancy-review.md#the-finer-law-below-the-mesh) follow from the first-entry law.

**Above the mesh**, $N\delta_N\to\infty$, let $r_N=e^{-t_N}$ and $s_N=\sqrt{r_N/N}$. [`gaussian_cutoff_band`](../../ParticleBandCutoff.lean) now gives $q_K-r_N=O_{\Pr}(s_N)$. One [error estimate](../../ParticleBandTotal.lean) gives a common $B$ for the two strict totals at $r_N\pm As_N$. Choose $A>B+1$. Off the exceptional events, $|v_K-r_N|<s_N$ and each total is within $Bs_N$ of its level. The [exact bridge](../../ParticleBandBridge.lean) gives $r_N-As_N\le q_K<r_N+As_N$. [The choice of centre](band-review.md#why-the-exact-centre-matters) affects this scale.

[Historical avoidance](../../ParticleBandAvoid.lean) is exponential up to uniform absolute error in $\{z<2r_N\}$. The [live bounds](../../ParticleBandLaw.lean) use strict inner and outer cuts. A [vanishing difference of budgets](../../ParticleBandClear.lean) gives the exponential formula at the exact fluid cut. [`gaussian_band_cutoff`](../../ParticleBandFluctuation.lean) gives a nondegenerate Gaussian law inside the band. [`gaussian_band_strip`](../../ParticleBandStripLimit.lean) combines this law with the entrance probability at each fixed offset. [The joint law](../../ParticleBandJoint.lean) identifies the same draw across levels. The [uniform profile](../../ParticleBandProfile.lean) includes the tied maximum. [Proof](band-review.md#one-gaussian-draw-for-the-whole-band)

## A shorter route to adaptive evidence

The [likelihood argument](../../ParticleRawLikelihood.lean) proves the special live comparison in [phase 1](adaptive-joint.md#phase-1-live-likelihood-and-completed-evidence). The [uniform comparison for all original live tests](adaptive-joint.md#phase-2-all-original-live-tests) supplies the live coordinates in the full theorem.

For fixed $H$ and $\kappa>0$ the [raw survivor covariance rule and oracle](raw-variance.md) use their own rows. All $N-1$ survivors enter the fit, including the future seed, with divisor $N-1$ and the prescribed fallback at singularity. For $L=G(z)$ the proof combines [continuity of `likelihoodMass`](../../StoppingCrossing.lean) with the physical moments of the unit cut and the current maximum.

Let $\Lambda_k$ be the historical measure divided by $N$, $\mu_k$ the live empirical probability, $C_a=1_{\{z<a\}}$ and $\omega_G$ the modulus of continuity. The [strip estimate](../../ParticleRawLiveBound.lean) gives on every row
$$
 \left|\mu_k L-\Lambda_k(C_a L)-G(a)(1-\Lambda_k C_a)\right|
 \le \omega_G(|q_k-a|)\,|1-\Lambda_k C_a| .
$$
For $q_k\ge a$ the excess live labels lie in $[a,q_k]$, and no earlier deletion entered the strict cut. For $q_k<a$ all live labels are inside and the excess historical labels are deletions in $[q_k,a)$. At equality the correction is exact. This follows from [population balance](../../ParticleAdaptiveRecords.lean) and uses the same shift as [G4.45](../../ParticleAdaptiveGridExpansion.lean).

Take $a=e^{-t}$ and $k=\lfloor Nt\rfloor$. The fractional birth costs at most $2/N$. Uniform cutoff consistency and higher unit-cut moments give a vanishing root-$N$ error in supremum $L^2$. For the raw Gaussian record field $\Xi$, the live likelihood limit is therefore
$$
 V_t=\Xi_t(C_aL)-G(a)\Xi_t(C_a),\qquad
 \mathcal E_t=e^{-t}\Xi_t(L)+\int_0^t e^{-s}(\Xi_s(L)-V_s)\,ds .
$$
The [completed evidence projection](../../ParticleRawEvidenceProjection.lean) has uniform scaled error at most $1/\sqrt N$ with the exact deletion weights. The [common Gaussian law](../../ParticleRawSourceLaw.lean) uses [`rawXiCov`](../../ParticleAdaptiveRawCovariance.lean) in both slots. [Actual covariances](../../ParticleRawObservationScale.lean) converge after scaling by $N$. The [crossing gap](../../ParticleRawGapLLN.lean) localizes the [uncapped fixed-tolerance report](../../ParticleRawRandomTime.lean).

The [examples](CheckExtensions.lean#L3624) include $H=0$, repeated coordinates, constant marks, singular fits and partial cells. Shrinking adaptive tolerances need separate estimates because the proposal scale changes with the live cloud.

## Rates and further work

* **G1, G3, G4.** [G1 mean substitution](../../ParticleG1Rate.lean) costs $O(N^{-1/2})$ in $L^2$. First bound the martingale and drift errors of the [family pair recursion](../../ParticleFamilyRecursion.lean) at fixed times. In the [G3 product](../../ParticleG3Recursion.lean) separate empirical centring, exact widths, the underlying Gram error and the difference between limiting and actual row variance. For [G4](../../ParticleG4.lean) keep the terminal time fixed while quantifying the uniform reset-time error. The [mirror edge](rates-and-diagnostics.md#which-rates-are-supported) deserves a separate bias calculation.
* **General schedules.** [`ScheduleBound.change`](../../ParticleLateRegular.lean) enters the [discounted drift](../../ParticleLateDriftMoment.lean) twice. First it bounds the change of the reference mark divided by its volume. Then it bounds the cost of moving from the reference cutoff to the random one. Retain the first bound and try averaging the second over the live labels and discounted widths using the [rank integral](../../ParticleLateAreaMoment.lean). Reversibility alone gives no pointwise cutoff regularity.
* **Later extensions.** [F1](branching.md) offers a second explanation of family dependence. Wider batches with regular marks require derivative control along backward tests. Neither blocks the stated next results.

## Verification and handoff

The [Lean checks and audit counts](next-session.md#recheck-from-the-project-root) include the endpoint proofs and public examples.

The [deterministic checks](check_review.py) passed 28,585 exact comparisons of the count and live likelihood identities on small rank grids, 56,007 reciprocal drift checks and 48 synthetic G3 posterior replays. The replays check the score algebra only. The [separate simulation](endpoint_pilot.py) uses the original simulator. Run both from the project root.

~~~sh
PYTHONPATH=. python3 -B research/particle-landscape/check_review.py
PYTHONPATH=. python3 -B research/particle-landscape/endpoint_pilot.py
~~~

For each new proof, compile the smallest module, instantiate the result through the public import, then send the compiled argument and its assumptions for independent Claude Opus 5.5 review. Recheck the assembled theorem, including quantifier order, ties, exact widths and the claimed kind of convergence, before updating the proved status.
