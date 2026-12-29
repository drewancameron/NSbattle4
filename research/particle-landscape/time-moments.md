# Actual stopping-time moments

**[Positive mesh time moments under `Model` alone](time-travel.md).** For $N\delta_N\to\rho>0$ the [Lean theorem](../../ParticleTimeModelEndpoint.lean) supplies the exact fluid crossing, weak law and first two moments of $N^{\min(1/2,2b/d)}(t_N-K/N)$ in all dimensions. It uses the original Gaussian sampler with all ties and the first strict uncapped post-replacement hit. The [travel bound](../../ParticleTimeTravelBound.lean) follows a single surviving line through nested likelihood cuts. The [squared errors are uniformly integrable](../../ParticleTimeModelEvents.lean) even for oscillating ratios bounded away from zero when $\delta_N\to0$.

**[28 December 2026](time-ridge.md).** The new [ridge family](../../ParticleTimeTrap.lean) has a Gaussian limit below the mesh even as its actual time variance diverges. For **every** model, [each row has finite moments of all positive orders](time-ridge.md#why-all-fixed-row-moments-are-finite) at every positive tolerance. On the same family the first two moments converge at every positive mesh ratio, despite failure of `PriorLogTail`.

[Lean interface](../../ParticleTimeMoments.lean) · [Public examples](CheckExtensions.lean) · [Mesh law](endpoint-plan.md) · [Below the mesh](occupancy-review.md#the-finer-law-below-the-mesh)

Use `import ParticleExtensions` and `open ParticleReview.Shrinking`. The results concern the [original Gaussian walk](../../Challenge.lean) with $N=n+2$ labels, fixed proposal covariance and a fixed positive number of attempts. The prior need not be Gaussian. Keep every tied survivor, the fresh deletion order and the post-replacement live mean. Write $K$ for the first strict uncapped evidence hit, $\tau_N=K/N$ for [`firstHitTime`](../../StoppedPathDelta.lean#L40), $Z$ for the evidence and $p=2b/d$.

Use a deterministic sequence $\delta_N>0$ tending to zero. Take the [exact fluid crossing](../../ParticleShrinkingGaussian.lean) $t_N>0$ satisfying
$$
 e^{-t_N}m(t_N)=\delta_N\big(Z-e^{-t_N}m(t_N)\big),
$$
where $m(t)$ is the fluid live mean likelihood. The observed live mean at the hit is $m_K$. An early stop has positive advance $D_N=t_N-\tau_N$. The time limits that involve peak geometry use $x_*$ with $V(x_*)=0$.

## At the population mesh

Assume $N\delta_N\to\rho>0$ and $d\ge4b$. Put $u=\rho Z$, let $c_M$ be the [peak coefficient](../../ParticleMeshHitResult.lean#L18), and take independent $A\sim$ [`meshRankLaw` at $(u,p)$](endpoint-plan.md#deterministic-description-of-the-rank-law) and $G\sim\mathcal N(0,V_\infty)$, where $V_\infty=$ `lateVariance M`. The [weak limit](../../ParticleMeshEndpoint.lean) of $N^pD_N$ is
$$
 Y=c_M\left(A-\frac{u^p}{1+p}\right)+\mathbf 1_{\{d=4b\}}G/Z.
$$
The law has finite second moment and **strictly positive variance** under the original model assumptions.

**Lean interface.** Import `ParticleExtensions` and open `ParticleReview.Shrinking`. Use [`mesh_time_endpoint_model M hδ hr hρ`](../../ParticleTimeModelEndpoint.lean). For an existing crossing use [`mesh_time_moments_model M hx hδ hr hρ ht hdim`](../../ParticleTimeModel.lean) in $d\ge4b$ or `mesh_time_gaussian_moments_model M hδ hr hρ ht hlt` in $d<4b$. The explicit bias and actual variance limits are `mesh_time_bias_variance_model` and `mesh_time_gaussian_bias_variance_model`. [Public calls](CheckExtensions.lean#L160)

**At and above the mesh.** For $\delta_N\to0$ and $N\delta_N\ge\rho_0>0$ eventually, use [`above_time_transfer_model`](../../ParticleTimeModelAbove.lean) to pass from a weak law to actual moments for powers $0<a\le\min(1/2,2b/d)$. Use `above_time_gaussian_moments_model` for $d<4b$. For $d>4b$ and $N\delta_N\to\infty$, `above_time_vanish_model` gives vanishing moments on the $N^{2b/d}$ scale. For diverging ratios use the [sharper laws](../../ParticleTimeBandEndpoint.lean) with actual moments at $d=4b$ and $d>4b$.

Use [`mesh_time_moments_of_energy`](../../ParticleTimeEnergyMesh.lean) and `mesh_time_bias_variance_of_energy` with [`MeshEnergy M E`](time-energy.md#the-three-estimates). The analogous call below the critical dimension is `mesh_time_gaussian_moments_of_energy`.

For [`mesh_time_moments_of_tail M hx hδ hr hρ ht hdim h`](../../ParticleTimeVolumeMesh.lean) and `mesh_time_bias_variance_of_tail` use [`MeshTimeTail M`](time-volume.md#when-convergence-follows). It suffices to have a single prior moment of order $2T\log 2$ of either $\log(1+A(x))$, with $A(x)$ the Lebesgue volume above $L(x)$, or $\log(1+|\log L(x)|)$. For $d<4b$ use `mesh_time_gaussian_moments_of_tail`.

An earlier sufficient condition is [`PriorDoubleLogTail M`](../../ParticleTimeDoubleLog.lean). For each $r>0$ this requires $\pi\{|\log L|\ge z\}\le(\log z)^{-r}$ for sufficiently large $z$. If $\log(1+|\log L|)$ has all positive moments under the prior, apply [`priorDoubleLogTail_of_moments M hi`](../../ParticleTimeDoubleMoment.lean). For [convergence of the first two moments](../../ParticleTimeDoubleMesh.lean) use `mesh_time_moments_of_double_log M hx hδ hr hρ ht hdim hdbl`. The same module gives `mesh_time_bias_variance_of_double_log` and `mesh_time_variance_of_double_log` for bias in the advance convention and variance about each row's own expectation. Write
$$
 \mu=c_M\left(\mathbb E A-\frac{u^p}{1+p}\right),\qquad
 v=c_M^2\operatorname{Var}(A)+\mathbf 1_{\{d=4b\}}V_\infty/Z^2>0.
$$
Then
$$
 N^p(t_N-\mathbb E\tau_N)\to\mu,\qquad
 N^{2p}\mathbb E D_N^2\to v+\mu^2,\qquad
 N^{2p}\operatorname{Var}(\tau_N)\to v.
$$

The [stronger `PriorLogTail M`](../../ParticleTimeMomentPrior.lean) condition is $\pi\{|\log L|\ge z\}\le C z^{-a}$ for $z\ge1$ and some $a,C>0$. Any finite positive moment of $|\log L|$ or of $V$ suffices by `priorLogTail_of_moment` or `priorLogTail_of_potential`. For $V(x)\le B(1+\|x\|^2)^s$ with $B,s>0$, `priorLogTail_of_growth` uses the spatial second moment already in `Model`. This includes quadratic potentials. No inverse likelihood moment is required.

The [implications](time-ridge.md#other-shrinking-tolerances) run from `PriorLogTail` to `PriorLogSqrtTail` to `PriorDoubleLogTail`. Use `priorLogSqrtTail_of_priorLogTail` and `priorDoubleLogTail_of_priorLogSqrtTail`. Under the polynomial condition the earlier interface [`mesh_time_moments M hx hδ hr hρ ht hdim hlog`](../../ParticleTimeMoments.lean) and `mesh_time_exact_moments M hx hr hdim hlog he` for $\delta_N=\rho/N$ also apply. At positive mesh ratios in dimension $d<4b$, use `mesh_time_gaussian_moments_of_double_log` for the Gaussian law with scale $\sqrt N$.

## What follows without a prior tail bound

* [`firstHitTime_geometric M`](../../ParticleTimeHoldLaw.lean) bounds the tail of $K$ for every $N$ and $\delta>0$. In particular, `firstHitTime_memLp M hδ n p` gives every finite integer moment and `firstHitTime_abs_integrable M hδ n a hq` gives every positive real absolute moment about an arbitrary center $a$.
* [`mesh_rank_moments`](../../ParticleTimeMomentRank.lean) gives first and second moments and variance convergence for the post-replacement average of $(Nz(X_i(K)))^\alpha$, where $z$ is the prior rank and $0<\alpha\le1$. The [cutoff bound](../../ParticleTimeMomentPeak.lean) gives $\Pr(Nq_K\ge y)\le C/y^3$ uniformly for $y\ge1$ on sufficiently late rows.
* [`meshRankLaw_unbounded`](../../ParticleTimeMomentSupport.lean) proves $\Pr(A_{\alpha,u}>B)>0$ for **every** finite $B$ and all $u,\alpha>0$. Together with square integrability this gives `meshRankLaw_variance_pos` in the range needed for time. The [independent sum](../../ParticleTimeMomentProjection.lean) then gives `meshEndpointLaw_variance_pos`.
* [`mesh_time_advance_moments`](../../ParticleTimeMomentMesh.lean) gives the first two moments and variance of $(N^pD_N)_+$ in the limit. [`mesh_time_moments_iff`](../../ParticleTimeMomentMesh.lean) reduces the two-sided result exactly to `NegligibleDelay`. The variable
  $$
   W_N=N^pD_N\mathbf 1_{\{\tau_N>t_N+2\}}
  $$
  is square integrable on every row. By [`mesh_time_moments_iff_integral`](../../ParticleTimeHoldMesh.lean) the equivalent delay condition is $\mathbb E W_N^2\to0$. [`mesh_time_moments_iff_remote`](../../ParticleTimeRegionMesh.lean) further restricts the integral to a [finite window on each row](time-volume.md#the-remote-record-criterion), with large superlevel volumes at every initial point and more than $e^N/2$ strict likelihood records in the remote, low-density region before the hit. [`mesh_time_moments_iff_radius`](../../ParticleTimeEnergyRadiusMesh.lean) also requires the scaled delay to exceed $e^{\lambda N}(1+\max_i\|X_i(0)\|)$ for any fixed $\lambda>0$. The [travel argument](time-travel.md) proves that this contribution vanishes. The [Lean proof of the bound on $K$](../../ParticleTimeTravelBound.lean) uses the original model alone.

**Why the rank term fluctuates.** Suppose $A_{\alpha,u}\le B$ almost surely. Choose $a>0$ so $a^\alpha/2\ge B+1$. At the deterministic mesh index, $Nv_k\to u$ with $v_k=e^{-k/N}$. If the completed total of the strict rank cut $z<a/N$, multiplied by $N$, is at most $u/4$, the live fraction in the cut is at most $1/2$ eventually. The other labels, including equality at the boundary, force the empirical rank moment to be at least $B+1$. Testing its weak limit against $\min(1,(x-B)_+)$ shows this event has vanishing probability. Thus the [limiting Laplace transform](../../ParticleTimeMomentSupportLaplace.lean) satisfies $e^{-a\psi(k)}\le e^{-ku/4}$ for each positive integer $k$. But [`meshExponent_sublinear`](../../ParticleTimeMomentExponent.lean) gives $\psi(k)/k\to0$ by dominated convergence using the integrable first-moment weight. This contradicts $u>0$.

## Other stopping scales

Each row below assumes `PriorLogTail M` and the same exact crossing. [`TimeMoments`](../../ParticleTimeMomentScale.lean) includes eventual square integrability, square integrability of the limit, and convergence of expectations, second moments and variances. For the first three rows, apply `TimeMoments.scale` to $a_ND_N$ to recover the scaled bias, mean squared error and actual variance of $\tau_N$. The [examples](CheckExtensions.lean) include the variance at a finite ratio. The next two theorems state those three limits directly. The last row gives `TimeMoments` for the corrected error.

Below the mesh let $N\delta_N\to0$, $R_N=1+\max(0,\log(1/(N\delta_N)))$, $J_N=\sqrt N/(NR_N)^p$. Let $E$ be exponential of rate $Tg_\Sigma(0)/p_\pi(x_*)$ given by [`fineRate M x`](../../ParticleFineHazardFactor.lean), independent of $G$. Here $g_\Sigma$ is the proposal density and $p_\pi$ is the prior density.

| Range | Quantity | Limiting variable for the moments | [Lean theorem](../../ParticleTimeMoments.lean) |
|---|---|---|---|
| Below, $J_N\to j<\infty$ | $\sqrt N D_N$ | $j c_M E^p+G/Z$ | `submesh_time_moments` |
| Below, $1/J_N\to j<\infty$ | $(NR_N)^p D_N$ | $c_M E^p+jG/Z$ | `submesh_time_inverse_moments` |
| Below, $J_N\to\infty$ | $(NR_N)^p D_N$ | $c_M E^p$ | `submesh_time_peak_moments` |
| $d<4b$, any shrinking sequence | $\sqrt N D_N$ | $G/Z$ | `shrinking_time_moments` |
| $d>4b$, $N\delta_N\to0$ or $\infty$ | $N^pD_N$ | $0$ | `shrinking_time_vanish_moments` |
| All dimensions, any shrinking sequence | $\sqrt N Z(D_N+\log(m_K/m(t_N)))$ | $G$ | `shrinking_time_corrected_moments` |

The [formal counterexample](time-ridge.md) below the mesh has a Gaussian weak limit and divergent unscaled absolute moments of every positive order, even about the best deterministic centers. At a positive mesh ratio it disproves necessity of `PriorLogTail`. At positive mesh ratios the [Lean proof](../../ParticleTimeModel.lean) works under `Model` alone.

## Tail estimates for the actual time

The [strict test and widths](../../model/Challenge.lean#L213) fix the observable. The fixed-horizon argument G5.68–69 motivates the moment transfer. The shrinking hit requires new bounds valid at random, unbounded indices. All probabilities and expectations use the original row law `runLaw M.toSamplerData n`.

1. **Split the clock.** Put $\beta=\delta_N/(1+\delta_N)$, $X=v_K m_K/\beta$, $F=v_K m(t_N)/\beta=Z e^{D_N}$ and write $T_k$ for the completed evidence. The [strict bracket](../../ParticleLateStopBracket.lean) gives $e^{-1/N}T_K\le X<T_K$. The [clock inequalities](../../ParticleTimeMomentClock.lean) give $|D_N|\le3|F-Z|/Z$ for $D_N\ge-2$. For $D_N<-2$ use $m_K\le1$ and eventually $m(t_N)\ge1/2$ to get $|D_N|\le2|\log X-\log Z|$.
2. **Control the regular part.** A cubic tail means a bound $C/y^3$ for every $y\ge1$ on all sufficiently late rows. The [sixth-power bound](../../ParticleBandHighTail.lean) over all completed indices gives a cubic tail for $\sqrt N|X-Z|$ by [`time_remainder_tail`](../../ParticleTimeMomentTail.lean). Testing a small rank cut $4\beta+4y^2/N$ in the small-threshold range gives the [weighted bound](../../ParticleTimeMomentGap.lean) for $\sqrt N\max(\delta_N,1/N)^{1/2-\alpha}|X-F|$, $0<\alpha\le\min(1/2,p)$. This controls $N^\alpha|D_N|$ off the delay event. That event has probability tending to zero. The two parts have disjoint supports, which gives the [exact criterion](../../ParticleTimeMomentBound.lean) whenever a weak limit at this scale is available.
3. **Keep the finer scale below the mesh.** For $1\le y\le\sqrt N$ the [entry estimate](../../ParticleTimeMomentEntry.lean) gives $\Pr(q_K\ge y^2/(NR_N))\le C/y^3$. If $R_N\le y$ use the ordinary cutoff estimate. Otherwise two blocks for entry and the [reciprocal drift estimate](../../ParticleTimeMomentClear.lean) for growth cost $O(e^{-cy}+N^{-2})$. The likelihood deficit is bounded by one. This range suffices for a [cubic tail](../../ParticleTimeMomentFine.lean) on $a_N|X-F|$ for $0<a_N\le\min(\sqrt N,(NR_N)^p)$. A finite limiting ratio permits a constant multiple. This argument makes no claim on the moments of $NR_N q_K$.
4. **Control very small completed totals.** For $z\ge N^3$ call a label low if $L\le e^{-z}$. Apply the [positive envelope](../../KernelComparison.lean) $I+K_1$ of one attempt $T$ times to the low indicator. The result dominates the indicator and all cutoff replacement probabilities of a low birth. Its prior integral is $2^T\pi(\mathrm{low})$. The chance that all initial labels miss the [set where this envelope is below one half](../../ParticleTimeMomentLowerSeed.lean) is at most $(2^{T+1}\pi(\mathrm{low}))^N$. Under the prior hypothesis a fixed number of these independent draws already gives $O(z^{-4})$. A good initial label survives intact while any low label remains. Its chance of seeding a high birth is at least $1/(2N)$ per step. Thus [the probability of persistence](../../ParticleTimeMomentLowerDrift.lean) with a good seed through $j=\lceil z\rceil$ is at most $N e^{-j/(2N^2)}=O(z^{-4})$. Until $j$ the nondecreasing live mean bounds $T_k$ below by $e^{-2z}/N$. After clearance, [all remaining widths and the live remainder](../../ParticleTimeMomentLowerPath.lean) carry at least the clearance likelihood. Hence [`time_log_lower_tail`](../../ParticleTimeMomentLower.lean) gives $\Pr(\exists k,\,-\log T_k\ge3z)\le C/z^4$.
5. **Pass to logarithms and moments.** For $y$ up to a constant times $(\sqrt N)^7$, use the Lipschitz bound on $[Z/2,1]$ and the fixed-accuracy bound of order 21 for any $T_k<Z/2$. For larger $y$ take $z=y/(6\sqrt N)$. This gives the [cubic tail for the log totals](../../ParticleTimeMomentLog.lean) simultaneously in $k$, hence for $\sqrt N|\log X-\log Z|$ by the bracket. Finally [dyadic clipping](../../ParticleTimeMomentTransfer.lean) bounds the gain in the second moment beyond radius $r\ge1$ by $8C/r$. Fatou gives square integrability, and bounded continuous tests transfer both moments. Subtract the squared row expectation to obtain the actual variance.

The [fixed-level counterexample](../../ParticleTimeTrapClearance.lean), [live-layer moments](../../ParticleBandLayerMoments.lean) and [corrected critical pivot](../../ParticleTimePilotPivot.lean) are proved. The [uncorrected time fit](time-fit.md) estimates the signed scaled bias and the actual variance for $d\ge4b$ when $N\delta_N$ eventually stays above a positive constant, including [unbounded ratios](../../ParticleTimeAboveFit.lean). The [uniform pivot](../../ParticleTimeClosure.lean) applies even when the ratios approach zero.
