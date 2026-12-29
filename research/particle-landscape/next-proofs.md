# Goal 8 after the positive mesh time moments

**28 December 2026 · All nine statements proved.** [Exact Lean checks](NextTargets.lean) · [Public calls](CheckExtensions.lean#L3150) · [Verification](next-session.md#recheck-from-the-project-root) · [Remaining questions](next-session.md#next-goals)

Import `ParticleExtensions` and open `ParticleReview.Shrinking`. The [nine proofs](NextTargets.lean#L97) use the original proposition definitions unchanged. They live outside the library so each proof checks the public interface. The table links to the library theorems.

| Statement | Public theorem | Scope |
|---|---|---|
| `ProjectedCuts` | [`gaussian_band_projected_cuts`](../../ParticleBandProjectedCuts.lean) | Every finite scalar projection of proportional strict-total deficits and corrected evidence. Empty lists, repeated levels and zero variance are allowed. |
| `CriticalTime` | [`above_time_critical_model`](../../ParticleTimeBandEndpoint.lean) | At $d=4b$ the limiting variance on the $\sqrt N$ scale is $V/Z^2+c^2C/6$. |
| `HigherTime` | [`above_time_higher_model`](../../ParticleTimeBandEndpoint.lean) | For $d>4b$ the scale is $\sqrt N\,r^{1/2-p}$. Both time theorems include the weak law and actual first two moments under `Model` alone. |
| `LayerMoments` | [`gaussian_band_layer_moments`](../../ParticleBandLayerMoments.lean) | At fixed offset $D$ the limit is $(G-D)_+$. At $D=0$ its second moment is $C/2$. |
| `EdgeMoments` | [`gaussian_band_edge_moments`](../../ParticleBandEdgeMoments.lean) | At offset $D$ from the observed maximum the limit in quadratic mean is $(-D)_+$. At zero this includes all ties. |
| `Presence` | [`gaussian_band_presence`](../../ParticleBandPresence.lean) | A live hit is likely exactly when the entrance budget below every fixed offset diverges. |
| `Absence` | [`gaussian_band_absence`](../../ParticleBandAbsence.lean) | The error in the Gaussian integral tends to zero uniformly over deterministic Borel sets on each row. |
| `CorrectedPivot` | [`mesh_time_corrected_pivot`](../../ParticleTimePilotPivot.lean) | For $N\delta_N\to\rho>0$ at $d=4b$, one earlier live minimum and its index suffice to replace the unknown fluid log mean. |
| `Clearance` | [`trapFamily_clearance`](../../ParticleTimeTrapClearance.lean) | At every fixed positive level and every fixed row of the ridge family, every positive moment of the normalized strict count diverges. |

The first seven results use $N\delta_N\to\infty$ at any rate. The [examples](CheckExtensions.lean#L3150) include all three dimension regimes, the increment between $r/2$ and $r$, a cancellation at repeated levels and two moving strips. The [positive mesh law](../../ParticleTimeModelEndpoint.lean) and the [below-mesh counterexample](time-ridge.md) concern different regimes.

## How the proofs fit together

* **Cuts and evidence.** The [conditional covariance](../../ParticleBandProjection.lean) comes from the intersection of strict cuts. The [prefix comparison](../../ParticleBandProjectionSource.lean) retains the initial sample, the response at $k+1$ and the pre-birth weight at $k$. [`PhaseTest`](../../ParticleMeshJointTest.lean) allows $\sqrt N\int|f-1|\,d\pi\to0$ and keeps the earlier `MeshTest` interface. The [phase calculation](../../ParticleBandPhase.lean) proves the mixed characteristic function on one fixed prefix. [The transfer](../../ParticleBandProjectedCuts.lean) lets $N$ tend to infinity before increasing the prefix length. The covariance matrix below describes the limiting projections. There is no assertion about convergence of actual cross moments at arbitrary proportional cuts.
* **Time.** The [step approximation](../../ParticleTimeBandApprox.lean) uses $m-1$ terms in the notation below. Lean indexes the number of terms directly. The [residual](../../ParticleTimeBandResidual.lean) is truncated in a neighbourhood of $r$ and its completed total is evaluated at $r$. The [variance identity](../../ParticleTimeBandStep.lean), [limit of finite projections](../../ParticleTimeBandLaw.lean) and [conversion to time](../../ParticleTimeBandDelta.lean) give the weak law. The number of cuts increases last.
* **Actual moments.** [`above_time_band_transfer_model`](../../ParticleTimeBandMoment.lean) also accepts oscillating ratios bounded below by a positive constant eventually. It assumes a weak law on the stated scale. On the [late event](../../ParticleTimeBandMomentDelay.lean) the proof bounds the second moment even on the $\sqrt N$ scale. For the far part outside a window $B_N$, [`free_far_part`](../../ParticleTimeFreeWindow.lean) applies the tail estimate at $\max(B_N,y)$ for $y\ge1$. The resulting cubic bound is uniform in the window. This explains why the window lemma needs no growth hypothesis on $B_N$.
* **Live fractions.** [A one-sided tail estimate](../../ParticleBandLayerRandom.lean) handles a random level by comparison at a deterministic lower level. [Quadratic agreement](../../ParticleBandLayerAgreement.lean) also allows drifting deterministic offsets with relative level tending to one. [Products and covariances](../../ParticleBandLayerProduct.lean) use two fixed offsets on the same run.
* **Moving sets.** The [joint estimate](../../ParticleBandAvoidJoint.lean) pairs historical avoidance with a strict cutoff event. A [finite grid](../../ParticleBandGrid.lean) of small Gaussian cell masses and [monotonicity](../../ParticleBandIntegral.lean) give a uniform error even for oscillating budgets. The [strip checks](CheckExtensions.lean#L3289) include alternation with the empty set. For a strip starting at $D$ with width parameter $\tau_N\to\infty$, comparison with every fixed positive parameter gives absence limit $\Phi(D)$ without any upper bound on width.
* **Other stops.** The pilot is [available by the terminal hit](../../ParticleTimePilot.lean) on every stream. Its [positive correction](../../ParticleTimePilotCorrection.lean) cancels the leading fluid log term. The fitted standard error already includes the population factor. As in the existing G3 statistic, a zero fitted error gives zero on that row. The [fixed-level example](../../ParticleTimeTrapConfinement.lean) instead holds the sampler row fixed and increases an auxiliary box index. [`trapFamily_clearance_moment`](../../ParticleTimeTrapClearance.lean#L52) proves the nonnegative integral is infinite. The [evidence stop](../../ParticleTimeHoldLaw.lean) still has finite positive moments on each row.

## Remaining work

The [uncorrected time fits](#uncorrected-time-fits) now cover every shrinking rate. The [six statements](TimeClosure.lean#L125) and a [finite bracket](time-fit.md#approximating-the-model-law) are proved. The [adaptive joint CLT](adaptive-joint.md) is proved. [Certified numerical evaluation](time-fit.md#first-assignments) remains a separate project. For full paths, test the [short-interval obstruction](horizon-review.md#what-the-original-covariance-forces) before attempting a sufficient window. [Posterior variance fits](moment-review.md#a-weaker-sufficient-condition-for-the-original-fit) remain separate from [adaptive evidence](proof-review.md#a-shorter-route-to-adaptive-evidence).

The original assignments and calculations follow for reference. The table above records the final theorem names and hypotheses.

## First assignments

| Owner | Independent first task | Deliverable and next handoff |
|---|---|---|
| Astra 1 | `ParticleBandLayerTail` and `ParticleBandLayerMoments` | [LayerMoments](#live-layers) at a fixed offset. Pass the scalar result to Opus, then prove `EdgeMoments` at the observed maximum. |
| Astra 2 | `ParticleBandAvoidJoint` and `ParticleBandPresence` | [Uniform historical avoidance jointly with a cutoff event](#arbitrary-moving-sets), then `Presence`. Reuse the joint estimate for `Absence`. |
| Astra 3 | `ParticleBandProjection` | [Two nested strict indicators](#the-joint-limit-to-test-first), their conditional covariance and comparison with `bandSource`. Hand the summed error bound to Fable 1. Extend to finite lists after the two-cut check. |
| Fable 1 | `ParticleBandPhase` | Prove the initial phase comparison and variance-weighted conditional Taylor estimate. Test the joint characteristic function against the fixed-prefix evidence noise. |
| Fable 2 | `ParticleTimeBandStep` | Prove the [deterministic marked comparison](#from-strict-cuts-to-time) and the step variance integral. These use no new joint limit. |
| Coordinator | Fix the common normalization, the import graph and the public statements. | Assemble `ProjectedCuts`, `CriticalTime` and the moment corollaries. Own `ParticleExtensions.lean`, `lakefile.toml`, examples, export inventory and handoff. |

The table records the original work order. Writers used separate modules with narrow imports. Fresh **Opus 5.5** checkers reviewed the compiled proofs against the equations and elaborated statements, followed by separate checks of the assembled proofs and public examples.

Finite weighted sums with zero evidence coefficient suffice for the higher-dimensional weak law. The [critical mesh pivot](#a-pivot-using-the-recorded-likelihoods) and [fixed-row clearance example](#fixed-level-clearance) are independent of the joint calculation.

## Common conventions

Use the [original Gaussian row](../../Challenge.lean) under `runLaw M.toSamplerData n`, $N=n+2$. Condition on the fresh deletion order before drawing the uniform seed from **all** $N-1$ survivors. Keep every tie, copy and rejected attempt. The [Lean specification](../../model/Challenge.lean#L213) defines widths $v_{j-1}-v_j$ with $v_j=e^{-j/N}$ and the post-replacement live remainder. Use the first uncapped $K\ge1$ with $R_K<\delta_N S_K$. Equality continues. The [proof crosswalk](proof-review.md#use-the-original-non-adaptive-proof-as-the-benchmark) covers G2T.3–7, G4.43–45 and G5.53–61. The fixed-horizon estimates enter at a fixed integer $J$ before any late limit.

Take deterministic $\delta_N>0$ tending to zero. Let $t_N$ be the exact [fluid crossing](../../ParticleShrinkingGaussian.lean), $r=e^{-t_N}$, $s=\sqrt{r/N}$, $v=v_K$, $\Delta=t_N-K/N$ and $q=q_K$ the maximum live prior rank after replacement. Write $z$ for prior rank, $T_K(f)$ for the completed total, $U(a)=T_K(1_{\{z<a\}})$ and $F_K(a)$ for the live fraction strictly below $a$. The [shift example](../../ParticleBandShiftLaw.lean) rules out replacing $r$ by $Z\delta_N$ at band precision in general.

Write $Z=M.\mathrm{evidence}$, $p=2b/d$, $c=$ `meshPeakCoefficient M x`, $C=$ `rareCoefficient M x` and $V=$ `lateVariance M` at $M.V(x)=0$. Set $\beta=\delta_N/(1+\delta_N)$, $X=v\bar L_K/\beta=$ [`normalizedRemainder`](../../ParticleLateStopRemainder.lean), and $E_N=\sqrt N(X-Z)$. In the next four sections assume $N\delta_N\to\infty$, so $r/\delta_N\to Z$ and $Nr\to\infty$.

## The joint limit to test first

For $0<u\le1$ define $D_N(u)=(ur-U(ur))/s$. The first test is a scalar characteristic function with arbitrary coefficients on $(D_N(1/2),D_N(1),E_N)$. The Gaussian covariance for these projections is

$$
\begin{pmatrix}
C/2 & C/2 & 0\\
C/2 & C & 0\\
0 & 0 & V
\end{pmatrix}.
$$

The [existing joint law](../../ParticleBandJoint.lean) requires $a_N/r\to1$. It cannot be applied to $r/2$. First prove the marginal at $r/2$ with variance $C/2$ using [`band_discounted_clt`](../../ParticleBandFluctuation.lean) and step 1 below. Then test the difference of the two deficits, also with predicted variance $C/2$. Zero cross-covariance with evidence gives independence once joint Gaussian convergence is established.

**Lean target `ProjectedCuts`.** For any fixed finite list $u_i\in(0,1]$ and real $w_i,b_0$, including repeated levels and cancellations, prove a centered normal limit for $\sum_i w_iD_N(u_i)+b_0E_N$ with variance

$$
C\sum_{i,j}w_iw_j\min(u_i,u_j)+b_0^2V .
$$

1. **Source normalization.** At each $u$, compare $D_N(u)$ with $\sqrt u\,\mathrm{bandSource}(ur,J,n)$, retaining the negative innovation sign in [`bandSource`](../../ParticleBandLinear.lean). Use [`band_source_near`](../../ParticleBandNear.lean) for $a_N=ur$, [`band_late_increment`](../../ParticleBandTail.lean) for $0<a\le2r$, the [total bound](../../ParticleBandTotal.lean) and `band_damping_one`. Reprove the scaling step of `band_common_source` for this constant ratio. The factor $\sqrt u$ changes its denominator $\sqrt{Nur}$ to $\sqrt{Nr}$.
2. **Conditional covariance.** For event $i+1$ let $P_i(u)$ be the prediction of rank below $ur$ given the deletion history. The covariance of the two centered indicators is exactly $P_i(\min(u,w))-P_i(u)P_i(w)$. Use [`band_predict_error`](../../ParticleBandPredictGap.lean) for each level and minimum. On $i<NJ$, the sum of the mean absolute errors against $ur/v_i$ is $o(Nr)$. Bound the sum of the product terms by these errors times bounded factors plus $O_J(Nr^2)$. The initial cloud has covariance $r\min(u,w)-r^2uw$ per label. Use [`band_response_variance`](../../ParticleBandVariance.lean) for the right-endpoint weights. The prefix coefficient is `bandVariance M x J`.
3. **Mixed phases.** For a linear combination, extract a bounded-variable version of the private `array_taylor` argument in [ParticleBandArrayTaylor](../../ParticleBandArrayTaylor.lean). The public `band_array_step` assumes a Bernoulli variance. Bound the summed third-order remainder by the largest scaled jump $O((Nr)^{-1/2})$ times the summed second moments. A uniform cubic error per birth can fail for slowly diverging $Nr$.
4. **Evidence on the same prefix.** Use the phase of the observed initial sample and past rare innovations times deterministic Gaussian factors for the future increments. The summed conditional drift should be $o(1)$ by steps 2–3. Expected absolute variation divided by $\sqrt N$ should be $O_J(\sqrt r+N^{-1/2})$, since the total expected absolute unscaled rare innovations cost $O_J(Nr)$. Pair the centered phase with the initial evidence phase as in [`MeshTest.driving`](../../ParticleMeshJointTest.lean), then apply [`mesh_birth_limit`](../../ParticleMeshJointLimit.lean) and the [total projection](../../ParticleMeshJointTotal.lean). Both coordinates have noise on the same prefix.
5. **Check the initial product separately.** The existing [`mesh_initial_limit`](../../ParticleMeshJointInitial.lean) assumes $N\int |f_N-1|\,d\pi=O(1)$. Here that quantity can grow as $\sqrt{Nr}$. Prove the sibling estimate with $\sqrt N\int |f_N-1|\,d\pi\to0$ by the same product difference bound and the bounded evidence test. Preserve the stronger `MeshTest.rare` interface used by [products](../../ParticleMeshProduct.lean). The [remainder proof](../../ParticleMeshJointRemainder.lean) is a template for the late comparison.
6. **Remove the prefix.** Use the [late evidence bound](../../ParticleLateRate.lean), `normalizedRemainder_gap` and step 1. First take $N\to\infty$ at fixed $J$, then $J\to\infty$ using `band_variance_limit` and [`lateVariance_rate`](../../ParticleLateVarianceLimit.lean). [`band_gaussian_transfer`](../../ParticleBandTransferCLT.lean) accepts scalar projections, including variance zero. This keeps the proof finite-dimensional.

## From strict cuts to time

For $0<p\le1/2$ the target scale is $a_N=\sqrt N\,r^{1/2-p}$. The proved law is

$$
a_N\Delta\ \Rightarrow
\mathcal N\left(0,\ c^2 C\,\frac{2p^2}{(1+p)(1+2p)}
   +1_{\{d=4b\}}\frac{V}{Z^2}\right).
$$

At equality the additional variance is **$c^2 C/6$**. The following reduction uses only a fixed finite list at each approximation step.

* Put $\ell=$ `likelihoodMass` and $g_m(z)=\frac c m\sum_{i=1}^{m-1}1_{\{z<r(i/m)^{1/p}\}}$ for $m\ge2$. Approximate $(L-\ell(r))/r^p$ by $g_m$ on $z<(1+\eta_m)r$, choosing $0<\eta_m<1$ with $(1+\eta_m)^p-1\le1/m$. By [`meshPeak_ellipsoid`](../../ParticleMeshHitEllipsoid.lean) and [`meshPeak_window`](../../ParticleFineDeficit.lean), for each fixed $m$ the residual there is bounded by a constant times $1/m$ for all sufficiently large $N$. Include $z=0$ separately.
* With probability tending to one, $r((m-1)/m)^{1/p}<q<(1+\eta_m)r$, by [cutoff tightness](../../ParticleBandCutoff.lean). Earlier deletions all miss the step support. Thus $v\bar g_m=T_K(g_m)$ exactly. Let $h$ equal the residual below $(1+\eta_m)r$ and zero elsewhere. This bounds $h$ globally and leaves its live mean unchanged on this event.
* **Evaluate the completed residual at the exact cut $r$.** Apply [`live_cut_total_le`](../../ParticleLateLive.lean) at $r$ to the normalized $h$. It gives

$$
|v\bar h-T_K(1_{\{z<r\}}h)|
\le \|h\|_\infty |U(r)-v|
\le \|h\|_\infty (|U(r)-r|+|v-r|).
$$

The two errors on the right are $O_P(s)$ and $o_P(s)$ by [`gaussian_band_test` at zero](../../ParticleBandFluctuation.lean) and [`band_weight_all`](../../ParticleBandWeight.lean). Using $(1+\eta_m)r$ in place of $r$ here would introduce an error of order $\eta_m r$, which can dominate $s$. The [deterministic mark bound](../../ParticleBandTotal.lean) controls the **centered** total of $1_{\{z<r\}}h$ at scale $s/m$. This centering avoids magnifying a deterministic peak-expansion error by $\sqrt{Nr}$.

Since $\beta Z=\pi(1_{\{z<r\}}L)$ and $\beta X=v\bar L_K$, subtract to obtain

$$
\beta(X-Z)=\ell(r)(v-r)+r^p\{T_K(g_m)-\pi g_m+R_{N,m}\},
\qquad
\lim_{m\to\infty}\limsup_N\Pr(|R_{N,m}|>\epsilon s)=0
$$

for each $\epsilon>0$. Use $v/r=e^\Delta$, $\Delta\to0$ in probability, $\ell(r)\to1$ and $\beta/r\to1/Z$. Divide by $s r^p$ to get

$$
\ell(r)a_N(e^\Delta-1)=
 \frac{\pi g_m-T_K(g_m)}s+
 \frac{\beta}r r^{1/2-p} E_N-\frac{R_{N,m}}s .
$$

For fixed $m$, the centered totals and the evidence on the right are tight on the stated scales. The residual divided by $s$ is tight by the same mark bound. Thus the left side is tight, and $\Delta\to0$ gives $a_N(e^\Delta-1-\Delta)=o_P(1)$. The resulting approximation to $a_N\Delta$ is

$$
\frac c m\sum_{i=1}^{m-1}D_N((i/m)^{1/p})+
1_{\{p=1/2\}}E_N/Z.
$$

Apply `ProjectedCuts`, then `band_gaussian_transfer` with $m\to\infty$. The weighted minimum sum is the integral of the squared step function on $[0,1]$ by the identity $\min(u,w)=\int_0^1 1_{y<u}1_{y<w}\,dy$. The step function divided by $c$ approximates $1-y^p$ uniformly within $1/m$, giving $\int_0^1(1-y^p)^2dy=2p^2/((1+p)(1+2p))$. As a sign check the proposed covariance with the limiting cutoff is positive, $c C p/(1+p)$.

**Moments.** For `HigherTime`, $a_N/N^p=(Nr)^{1/2-p}\to\infty$. The vanishing moments at $N^p$ do not control this scale. [The direct transfer](../../ParticleTimeBandMoment.lean) handles both `CriticalTime` and `HigherTime`. The following steps describe the case $N\delta_N\ge1$ eventually. The proof also allows an arbitrary fixed positive lower bound.

1. Use [`time_fluidGap_weighted_tail`](../../ParticleTimeMomentGap.lean) and $r/\delta_N\to Z$ with [`time_regular_tail`](../../ParticleTimeMomentBound.lean). Generalize [`time_free_window_tail`](../../ParticleTimeFreeWindow.lean) to this scale bounded by $\sqrt N$.
2. Keep the exceptional window $K/N>t_N+2$ with $e^{aN}<\sqrt N|\Delta|\le B_N$. Choose $a,B_N$ from [`firstHitTime_mesh_volume` and `firstHitTime_mesh_far`](../../ParticleTimeVolumeWindow.lean) at $1/N$. Use $K_\delta\le K_{1/N}$ eventually and $\sqrt N|\Delta|\le K_\delta$ on delay. Bound the cost for moderate initial volume or failure of [the reference travel bound](../../ParticleTimeTravelMesh.lean) by $B_N^2(e^{-e^N/(2N^2)}+e^{-N^2})$. Both terms vanish since [`timeMeshBound`](../../ParticleTimeFreeFar.lean) has $\log B_N=O(N\log N)$.
3. On the rest of the window use [`time_radius_square_vanish`](../../ParticleTimeEnergyRadius.lean) directly at root-population scale. Finish by [`time_moments_iff_exception`](../../ParticleTimeMomentCriterion.lean) and [`TimeMoments.scale`](../../ParticleTimeMomentScale.lean).

## Live layers

**Shortest proof.** Put $Q=(q-r)/s$, $a=r+Ds$, $H=(a-U(a))/s$, $W=|v-r|/s$ and $L_N(D)=\sqrt{Nr}(1-F_K(a))$. For each fixed real $D$ the target is `TimeMoments` with limit $(G-D)_+$ for $G\sim\mathcal N(0,C)$. This gives the mean, second moment and actual variance.

1. [`band_fraction_identity`](../../ParticleBandBridge.lean) gives $v(1-F_K(a))=(v-U(a))_+$ with all ties counted. [`band_fraction_error`](../../ParticleBandFraction.lean) gives $|L_N(D)-(H-D)_+|\le2W$, hence $|L_N(D)|\le|H|+|D|+2W$.
2. Combine [`band_deficit_tail`](../../ParticleBandMomentDeficit.lean) at `band_offset_ratio` with [`band_weight_tail`](../../ParticleBandMomentWeight.lean) divided by $s>0$. Use [`CubicTail`](../../ParticleTimeMomentTail.lean) for addition, constants and domination. Apply [`time_moments_of_tail`](../../ParticleTimeMomentTransfer.lean) to [`gaussian_band_layer`](../../ParticleBandFluctuation.lean). At $D=0$ the second moment should tend to $C/2$.
3. For mixed moments project [`gaussian_band_joint_layers`](../../ParticleBandJoint.lean) onto two coordinates and their difference. Transfer all three squares, then polarize. This covers different offsets. For deterministic $D_N$ with $a_N/r\to1$, use [`gaussian_band_agreement_L2`](../../ParticleBandMoments.lean) and [`band_second_zero`](../../ParticleBandMomentTransfer.lean) for $W$ to bound the mean squared error from $(Q-D_N)_+$ by $8\mathbb EW^2+2\mathbb E(H-Q)^2$.

**Observed edge.** At $R=Q+D$, prove $L_N(R)\to(-D)_+$ in quadratic mean. At $D=0$ this controls the scaled fraction tied at the *observed maximum*, a different quantity from the layer at $r$. Use [`gaussian_band_edge`](../../ParticleBandProfile.lean) and prove measurability by comparing each live rank with the random level in the finite sum. For $8\le y\le\sqrt{Nr}$, antitonicity and step 1 imply

$$
\{L_N(R)\ge y\}\subseteq\{-R\ge y/2\}\cup\{W\ge y/8\}
 \cup\{|\mathrm{bandAt}(-y/2)|\ge y/4\}.
$$

Indeed if $R>-y/2$, use $L_N(R)\le L_N(-y/2)$. Its deterministic level lies in $[r/2,r]$, so `band_deficit_six_tail` applies. For $y\ge\max(8,4|D|)$ the first event forces $|Q|\ge y/4$, so use [`band_max_tail`](../../ParticleBandMomentMax.lean). Above $\sqrt{Nr}$ the layer event is empty. Absorb thresholds below $\max(8,4|D|)$ into the constant. Apply `band_second_zero` to the centered difference, bounded on each row by $\sqrt{Nr}+|D|$. This avoids selecting a random mark in a deterministic-level tail estimate.

## Arbitrary moving sets

For a deterministic Borel $A=A_N$ put $A_D=A\cap\{z<r+Ds\}$, $B_N(A)=N\pi(A)\log(1/\delta_N)$, $\lambda=$ `fineRate M x` and $f_N(D)=\exp(-\lambda B_N(A_D))$. Let $\Phi(y)=\Pr(G<y)$ with $G\sim\mathcal N(0,C)$. Write $H(B)$ for no historical visit to $B$ through $K$, including initialization, and $M(A)$ for no live member of $A$ at $K$.

**Joint estimate.** For each fixed $y$, [the proof](../../ParticleBandAvoidJoint.lean) gives

$$
\Pr(Q<y,\ H(B))=\Phi(y)\exp(-\lambda B_N(B))+o(1)
$$

with one absolute error bound for **all** deterministic Borel $B\subset\{z<2r\}$ on that row. Adapt [`gaussian_band_avoid`](../../ParticleBandAvoid.lean). Use [`gaussian_band_prefix`](../../ParticleBandStripLimit.lean) and [`band_offset_pair`](../../ParticleBandOffset.lean) with [`band_visit_joint`](../../ParticleBandVisit.lean) for finite budget limits. For divergent budgets dominate by [`band_large`](../../ParticleBandLarge.lean). [`band_uniform`](../../ParticleBandUniform.lean) and [`band_fill`, `band_fill_top`](../../ParticleBandFill.lean) cover oscillation. Repair any nonmeasurable early rows by the empty set as in the private `band_repair`. Only a fixed $y$ is needed. Every fixed $A_D$ meets the support bound eventually.

**Presence.** The necessary and sufficient condition is

$$
\Pr(M(A_N))\to0\quad\Longleftrightarrow\quad
B_N((A_N)_D)\to\infty\quad\text{for every fixed real }D .
$$

* If budgets diverge, [`band_compare`](../../ParticleBandCompare.lean) gives $\limsup\Pr(M(A_N))\le\Phi(D)$ for each $D$. Let $D\to-\infty$.
* If the budget stays below some $B_0$ along a subsequence at a single $D$, then $\{Q<D\}\cap H(A_D)\subseteq M(A)$. The joint estimate gives a lower limit at least $\Phi(D)e^{-\lambda B_0}>0$ there. A difference of marginal probabilities would be insufficient.

**Absence.** [The proof](../../ParticleBandAbsence.lean) gives $\Pr(M(A))=\int f_N\,d\Phi+o(1)$ uniformly over deterministic Borel $A$, allowing oscillating budgets and arbitrary mass outside the band. On $l\le Q<u$,

$$
H(A_u)\ \Longrightarrow\ M(A)\ \Longrightarrow\ H(A_l).
$$

Use `mass_live_le_currentMass` and `band_missed_of_live` as in `band_compare`. The right implication keeps visits strictly below the lower cutoff, including when $Q=l$. Subtract joint estimates at $u,l$ for each fixed target to bracket the cell probability by $f_N(u)$ and $f_N(l)$ times the Gaussian cell mass, up to vanishing error. Take a fixed finite grid with each tail and each cell of mass at most $\epsilon$. For large $N$, $f_N$ is antitone, measurable and in $[0,1]$. The total gap between the two sums is at most $\epsilon\sum_i(f_N(l_i)-f_N(l_{i+1}))\le\epsilon$. Control both tails separately, then let $\epsilon\downarrow0$.

**Checks.** The [public examples](CheckExtensions.lean#L3289) cover oscillating and diverging strips. Recover [`gaussian_band_strip`](../../ParticleBandStripLimit.lean) for a thin strip starting at $D_0$ with fixed budget $\tau>0$. Alternate the strip with the empty set to test uniformity. For a strip of width $o(s)$ and diverging budget starting at $D_0$, the predicted absence limit is $\Phi(D_0)$. The formula concerns deterministic targets and makes no assertion of conditional independence given the observed maximum.

## A pivot using the recorded likelihoods

**Switch to $N\delta_N\to\rho\in(0,\infty)$.** At $d=4b$ the goal is a Gaussian pivot for the unknown exact crossing $t_N$. The [existing corrected pivot](../../ParticleLateStopClock.lean) contains the deterministic live mean $m_N=\mathrm{fluidLiveMean}(t_N,L)$. Remove that unknown term using one earlier observation on the same run.

1. Set $\delta'_N=\max(\delta_N,1/\sqrt N)$ and record the minimum live likelihood at its first strict hit $K'$. [`stopIndex_antitone`](../../ParticleOccupancyAnnulus.lean) gives $K'\le K$ on every stream. Let
   $$
   \widehat c=\frac{1-\min_i L_i(K')}{v_{K'}^p}.
   $$
   Prove the minimum equals $\ell(q_{K'})$ by order reversal and attainment on the finite cloud. Use [`gaussian_stop_cutoff_relative`](../../ParticleModerateCutoff.lean) at $\delta'_N$ and [`gaussian_stopping`](../../ParticleShrinkingGaussian.lean) at both tolerances. Then $q_{K'}/v_{K'}\to1$, $\widehat c\to c$ and $Nv_K\to\rho Z$ in probability. The proof uses ranks to establish consistency. The statistic needs only the earlier minimum and index.
2. The [exact log identity](../../ParticleLateStopClock.lean) gives $\Delta+\log\bar L_K=\log(X/Z)+\log m_N$. By [`mesh_peak_fluid`](../../ParticleMeshHitPeak.lean), $N^p(1-m_N)\to c(\rho Z)^p/(1+p)$. Linearize the deterministic logarithm at one. For $p=1/2$, $\sqrt N[\log m_N+\widehat c\,v_K^p/(1+p)]\to0$ in probability. The **plus sign** cancels the negative deterministic term.
3. Apply `shrinking_time_corrected_all` and Slutsky with [`g3EvidenceVariance_late`](../../ParticleLateInferenceFit.lean) and [`lateVariance_pos`](../../ParticleLateVarianceLimit.lean). The `CorrectedPivot` target is
   $$
   \frac{X}{\mathrm{g3EvidenceSE}_K}
   \left[\Delta+\log\bar L_K+\frac{\widehat c\,v_K^p}{1+p}\right]
   \Rightarrow\mathcal N(0,1).
   $$
   [`g3EvidenceSE`](../../ParticleG3Completed.lean) already divides by $\sqrt N$. Check the finite-row convention at zero fit. For $p<1/2$ this argument gives a corrected error $o_P(N^{-p})$ only. A root-population pivot would require additional accuracy.

### Uncorrected time fits

**Proved at every shrinking rate.** [Proof and formulas](time-fit.md) · [Lean examples](CheckExtensions.lean#L3491) · [Deferred numerical work](time-fit.md#first-assignments)

For $d\ge4b$, use [`mesh_time_upper_all`](../../ParticleTimeClosure.lean) for the uniform pivot and `mesh_time_interval_all` for inversion at interior thresholds. The Gaussian coefficient in `TimeClosure.upper` is $N^{2b/d-1/2}\sqrt{\widehat W}$. The [actual moment comparison](../../ParticleTimeAboveFit.lean) allows unbounded ratios with an eventual positive lower bound.

**Earlier compact result.**

The [rank table](../../ParticleTimeFitTable.lean) is continuous and the law [has no atoms](../../ParticleMeshRankAtomless.lean) for $0<p\le1$. For $d\ge4b$ use [`mesh_time_fit_compact`](../../ParticleTimeFitEndpoint.lean) to estimate the signed scaled bias and actual variance, and `mesh_time_upper_compact` for a uniform pivot. The [inversion theorem](../../ParticleTimeFitInterval.lean) gives measurable finite endpoints at interior thresholds. The rank table requires model information. A limiting ratio is unnecessary when the ratios stay in a compact positive interval.

## Fixed-level clearance

**Independent counterexample.** The [earlier construction](moment-review.md#fixed-level-clearance) can be shortened using the existing [ridge family](../../ParticleTimeTrapFamily.lean). The target `Clearance` concerns `Moderate.firstStrictCount` at a fixed level $b_0>0$ and a fixed row $n$. The [evidence hit](../../ParticleTimeHoldLaw.lean) has its own stopping rule and every positive moment on each row.

* Hold $N=n+2$ fixed. Take $s=j+2$ with $j\ge n$ increasing, $A=$ `trapBox s`, $B=$ `trapBox (s-1)` and $m=$ `trapWait s`. Extract the private density and separation facts used in [`trapFamily_delay`](../../ParticleTimeTrapRare.lean). Invoke [`time_trap_kernel`](../../ParticleTimeTrapKernel.lean) and [`time_trap_event`](../../ParticleTimeTrapEvent.lean) on **row $n$**. Use the event with its extra inward jump and drop that conclusion after bounding the probability.
* [`trap_cost`](../../ParticleTimeTrapCost.lean) at auxiliary index $j$ gives a lower bound $e^{-50s^3}$ since $\pi(A)^{n+2}\ge\pi(A)^{j+2}$. Fix a point of rank $e^{-b_0}$ using [the shell argument for `likelihoodMass_pos`](../../StoppingCrossing.lean). By `trapFamily_outer` the likelihood throughout $A$ eventually falls below this point's positive likelihood. Rank order then puts all of $A$ above the cut. Thus $J=$ [`firstStrictCount`](../../ParticleModerateHitCount.lean) satisfies $J\ge m$ on that event up to the [null miss](../../ParticleModerateClear.lean). Account for the search starting at index zero.
* [`trapWait_large`](../../ParticleTimeTrapScale.lean) gives $m\ge e^{s^4/4}$ eventually. For every fixed $q>0$, $(m/N^2)^q e^{-50s^3}\to\infty$. Conclude `¬ Integrable` or infinite lower integral. A real Bochner integral alone cannot express failure of integrability.

The [posterior fit example](moment-review.md#the-posterior-fit-at-the-first-strict-evidence-stop) still needs a separate calculation with one protected label and a lower likelihood bound on the low region. Reusing the clearance event unchanged would omit the cost of avoiding the protected parent.

## Review and release

**Planning checks on 28 December.** Three Astra agents examined the time law, live layers and inference. Two Fable 5.2 sessions examined the time reduction and competing goals. Four independent Opus 5.5 readings covered the time calculation, moving sets, fitted inference, and the proposed statements with emphasis on layers and clearance. Review prompted the explicit cut at $r$ in the residual bound, the offset-dependent tail threshold and the distinction between marginal and joint avoidance. These were strategy reviews. The [verification record](next-session.md#recheck-from-the-project-root) covers the compiled proofs and public examples.

`lake env lean research/particle-landscape/NextTargets.lean` passed. The [existing deterministic checks](check_review.py) also passed. The exact arithmetic tests in that script verified $|r(1-F_K(a))-(q-a)_+|\le 2|v-r|+|(a-U(a))-(q-r)|$ in 85,755 cases. The step variance sums agreed with the squared-profile calculation for $p=1/2,1/3,1/4,1/8$ and $m=2,4,8,32,128$. These tests check algebra only.

| Independent check | Reject the proof if it relies on |
|---|---|
| Layers and moving sets | A deterministic-level bound evaluated at a random level, discarded tied labels, or applying the finite-budget theorem to an oscillating sequence |
| Time projection | Equality of all proportional cuts, independence inferred from marginals, a dropped initial term, a left-endpoint response coefficient or an exchange of the $N,J,m$ limits |
| Time moments | Transfer from the smaller $N^p$ scale for $p<1/2$, or discarding a rare event without bounding its second moment |
| Fitted inference | Knowing the fluid mean, using future likelihoods, a second factor of $\sqrt N$, or inferring normality from variance consistency |
| Clearance | Varying the sampler row with the auxiliary box index, or forgetting that a miss returns zero |

At each merge build the smallest module and check the result through `import ParticleExtensions`. Add real calls to [CheckExtensions.lean](CheckExtensions.lean) and update [check_exports.py](check_exports.py). Send the assembled result and the examples for fresh review. Run the [full recheck](next-session.md#recheck-from-the-project-root) before recording a theorem as proved. Include $d=4b$ and both strict sides, arbitrarily slow $N\delta_N\to\infty$, repeated levels, equality at the stop and distinct Gaussian centres with correlated covariances. Keep `computo/` untouched.

**After these targets.** The [one-interval horizon obstruction](horizon-review.md#what-the-original-covariance-forces) should precede any claim about explicit sufficient windows. The [weaker inverse-moment condition for the posterior fit](moment-review.md#a-weaker-sufficient-condition-for-the-original-fit) and [adaptive evidence](proof-review.md#a-shorter-route-to-adaptive-evidence) are independent projects. Neither supplies an input needed for the time law.
