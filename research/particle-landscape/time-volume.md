# Positive mesh moments and remote likelihood records

**28 December 2026.** This proof gives sufficient conditions in terms of the tails of two prior observables and reduces the general problem to a second moment on paths with many remote strict records. [The later energy argument](time-energy.md) handles arbitrary potentials for a broad class of priors, resolves the anisotropic example below and further restricts the event under `Model` alone.

[Public calls](CheckExtensions.lean#L275) · [Moment formulas](time-moments.md#at-the-population-mesh) · [Mesh law](endpoint-plan.md) · [Example below the mesh](time-ridge.md)

Import `ParticleExtensions` and open `ParticleReview.Shrinking`. Use the [original Gaussian sampler](../../Challenge.lean) with $N=n+2$ labels, $T$ attempts per birth, fresh deletion order and all tied survivors. Let $K$ be the first strict uncapped hit after replacement, $\tau_N=K/N$, $\delta_N>0$ and $N\delta_N\to\rho>0$. Use the exact fluid crossing $t_N>0$ given by `remainderCentre M (t n) = δ n * deadCentre M (t n)`. Set
$$
 p=\min(1/2,2b/d),\qquad X_N=N^p(t_N-\tau_N),\qquad c=T\log 2.
$$
For $d\ge4b$ take $V(x_*)=0$ and use the [mesh endpoint law](../../ParticleMeshEndpoint.lean). For $d<4b$ use the centered Gaussian with variance $V_\infty/Z^2$. [`TimeMoments`](../../ParticleTimeMomentScale.lean) includes square integrability of the limit, eventual square integrability on the rows, and convergence of the means, second moments and actual variances. [All positive absolute moments](../../ParticleTimeHoldLaw.lean) are finite on every row.

## The remote record criterion

Write $A(x)=\operatorname{Leb}\{y:L(y)>L(x)\}$ for the [strict superlevel volume](../../ParticleTimeVolumeGauge.lean). This uses Lebesgue measure. The prior rank uses $\pi$ instead. Coercivity gives $A(x)<\infty$. The smallest live volume $U_j=\min_i A(X_i(j))$ [cannot increase](../../ParticleTimeVolumeBest.lean).

A [strict record](../../ParticleTimeRegionBudget.lean) at birth $j+1$ means that its likelihood exceeds the best of **all** live likelihoods at $j$. Tied copies add nothing. Write $R_N(j)$ for the number of these records through event $j$ whose locations $y$ satisfy **both**
$$
 \|y\|>e^{N/(2d)},\qquad p_\pi(y)<e^{-N/2}.
$$
Here $p_\pi$ is the prior density. For fixed $a,C>0$ put $B_N(C)=\exp(cN\log N+CN)$. The event [`timeRemoteWindow`](../../ParticleTimeRegionWindow.lean) is
$$
 E_N(a,C)=\left\{
 \begin{aligned}
 &\tau_N>t_N+2,\qquad e^{aN}<\sqrt N\,|t_N-\tau_N|\le B_N(C),\\
 &U_0>e^N,\qquad R_N(\lfloor e^{aN}\rfloor)> e^N/2
 \end{aligned}\right\}.
$$
Every initial point must have a large superlevel volume. The record count is on a deterministic prefix strictly before $K$ on this event, since there $\sqrt N\,|t_N-\tau_N|\le K$.

**Exact criterion.** Under `Model` alone, the first two moments of $X_N$ converge to the moments of its weak limit if and only if
$$
  \text{for every fixed } a,C>0,\qquad
  \mathbb E[X_N^2\,\mathbf 1_{E_N(a,C)}]\longrightarrow0 .
$$
Use [`mesh_time_moments_iff_remote M hx hδ hr hρ ht hdim`](../../ParticleTimeRegionMesh.lean) for $d\ge4b$ or `mesh_time_gaussian_moments_iff_remote M hδ hr hρ ht hlt` for $d<4b$. For sufficiency one may test just the particular pair supplied by [`mesh_time_remote_criterion`](../../ParticleTimeRegionWindow.lean), since the estimates outside that window already give convergence there. Once the moments converge the integral vanishes for every pair. Conversely, one pair with a nonvanishing contribution would refute convergence. The universal formulation avoids having to choose these constants in advance.

## When convergence follows

The [sufficient condition `MeshTimeTail M`](../../ParticleTimeVolumeMesh.lean) is the disjunction
$$
 N^{2c}\,\pi\{A(x)\ge e^N\}\to0
 \qquad\text{or}\qquad
 N^{2c}\,\pi\{|\log L(x)|\ge e^N\}\to0 .
$$
Use `mesh_time_moments_of_tail M hx hδ hr hρ ht hdim h` and `mesh_time_bias_variance_of_tail` for $d\ge4b$, or `mesh_time_gaussian_moments_of_tail M hδ hr hρ ht hlt h` for $d<4b$.

| Sufficient hypothesis | How to obtain `MeshTimeTail M` |
| --- | --- |
| $\log(1+A)$ has finite prior moment of order $2T\log 2$ | `meshTimeTail_of_log_volume M hi` |
| $\log(1+\lvert\log L\rvert)$ has finite prior moment of the same order | `meshTimeTail_of_double_log M hi` |
| $A(z)\le C(1+\lVert z\rVert^2)^s$ for some $C,s>0$ | `meshTimeTail_of_growth M h` |
| $V(y)<V(z)$ implies $\lVert y-x\rVert\le k\lVert z-x\rVert$ for one center $x$ and $k>0$ | `meshTimeTail_of_eccentricity M hk h` |
| For one center $x$, $\lVert y-x\rVert\le\lVert z-x\rVert$ implies $V(y)\le V(z)$ | `meshTimeTail_of_radial M h` |

The [growth argument](../../ParticleTimeVolumeGrowth.lean) bounds $A^{1/s}$ by a multiple of $1+\|z\|^2$, integrable by `Model.moment`. A containing ball of polynomial radius suffices and its center may depend on $z$. For radial potentials use `mesh_time_moments_radial` or `mesh_time_gaussian_moments_radial` directly. In the first call, supply `hx` at the radial center, which minimizes $V$ by the radial ordering. There is no symmetry condition on the prior. Fixed ellipsoidal contours give bounded eccentricity by norm equivalence.

At the stated moment order, [dominated convergence](../../ParticleTimeFreePower.lean) applies to $N^{2c}\mathbf 1_{\{g\ge e^N\}}$ with dominator $\log(1+g)^{2c}$ for $g=A$ or $g=|\log L|$. This improves the [earlier all-orders test](time-ridge.md#why-moments-converge-at-a-positive-mesh-ratio). The exponent here is sufficient. Its optimality is unknown.

## How the window arises

**Lower cutoff.** At $z=N^3$, $2^{T+1}\pi\{|\log L|\ge z\}\to0$ since the likelihood is positive. The $N$th power is eventually smaller than $e^{-4aN}$ for each fixed $a>0$. Thus [`time_free_log`](../../ParticleTimeFreeLog.lean) gives a uniform cubic tail through $e^{aN}$ for the root-population error of the log normalized remainder at the hit. On $\{\tau_N>t_N+2\}$ the [delay is at most twice the log error](../../ParticleTimeMomentClock.lean). The [regular part](../../ParticleTimeMomentBound.lean) covers the remaining paths.

**Upper cutoff.** Fix a highest label at $x$. During the first $N$ births, grow a [group of eligible seeds](../../ParticleTimeFreeDefs.lean) in the unit ball about $x$ with $L(y)\le L(x)$ and $\Pr(L(x+G)\le L(y))\ge\varepsilon$ for a raw Gaussian increment $G$. The probability is evaluated from the tracked point $x$ before the Metropolis test. A [translated Gaussian bound](../../ParticleTimeFreeKernel.lean) works from every member. Rejection also keeps the walk in the group. While the deleted likelihood is below the quantile threshold, the victim is outside the group. Once ready, it suffices to keep the highest likelihood from increasing. During the next $N$ births request exact copies of $x$ until all likelihoods tie.

At step $r=1,\ldots,N$ of either phase, [at least $r/2$ survivors are eligible](../../ParticleTimeFreePath.lean). The [conditional success bound](../../ParticleTimeFreeStep.lean) is $b_0r/(2N)$ for a model constant $b_0>0$. With all likelihoods tied, every survivor can give a tied birth with probability at least $2^{-T}$ by symmetry and convexity. Choose
$$
 m=\left\lceil N\left(1+\log\frac{1+\delta_N}{\delta_N}\right)\right\rceil
   =N\log N+O(N),\qquad \ell=2N+m+1 .
$$
Now $e^{-m/N}<\delta_N/(1+\delta_N)$ gives the strict test after the tied deletions. [`firstHitTime_geometric_factorial`](../../ParticleTimeFreePhase.lean) bounds survival past $j\ell$ by $(1-q_N)^j$ with
$$
 q_N=\frac1N\left[N!\left(\frac{b_0}{2N}\right)^N\right]^2 2^{-Tm}.
$$
Both factorials matter. The first two phases cost $O(N)$ in negative log probability. The last costs $cN\log N+O(N)$. Thus for some $C>0$ on all sufficiently large rows, [`firstHitTime_mesh_far`](../../ParticleTimeVolumeWindow.lean) gives $\Pr(K\ge y)\le y^{-3}$ for all $y\ge B_N(C)$.

[`time_moments_iff_window`](../../ParticleTimeFreeWindow.lean) combines these bounds on the original run. Only the first line of $E_N(a,C)$ remains at this stage. The interval is finite on each row and grows with $N$. Necessity for any smaller upper cutoff follows by containment. The second line follows from the two estimates below.

## Why many remote records are necessary

**Volume decrease or stop.** After the two preparatory phases, consider the first strict improvement in the next $m$ births. The [shell](../../ParticleTimeVolumeGauge.lean)
$$
 \{y:L(y)>L(x),\ A(x)-u\le A(y)\}
$$
has Lebesgue volume at most $u$ by nesting. A strict improvement cannot be copied from a survivor. The [replacement density bound](../../ParticleTimeVolumeBirth.lean) therefore charges at most $C_0 u$ per birth for this shell. Take $u=e^{-N}$ so $mC_0u\le1/2$ eventually. If there is no improvement, the tie gives the stop. Otherwise a decrease of at least $u$ suffices. The [block bound](../../ParticleTimeVolumeBlock.lean) for stopping or decreasing $U$ by at least $u$ is at least $q=e^{-DN}$ for a model constant $D>0$ on large rows. It holds on every measurable surviving history event at the start of the block.

For an adapted nonincreasing observable $W$ satisfying this bound write $F_j(v)=\{W_0\le H,\ j<K,\ W_j\ge v\}$. Applying the bound on the band $v\le W_j<v+u$ gives
$$
 \Pr(F_{j+\ell}(v))\le(1-q)\Pr(F_j(v))+q\Pr(F_j(v+u)).
$$
[Induction](../../ParticleTimeVolumeSurvival.lean) gives $\Pr(F_{k\ell}(v))\le\exp((H-v)/u-kq/2)$. No independence between blocks is needed. Take $H=e^N$, $v=0$ and $k=\lceil e^{(D+4)N}\rceil$. [The block count](../../ParticleTimeVolumeScale.lean) satisfies $k\ell\le e^{aN}$ for $a=D+6$ eventually. With $W=U$, [`firstHitTime_mesh_volume`](../../ParticleTimeVolumeWindow.lean) yields
$$
 \Pr(U_0\le e^N,\ e^{aN}<K)\le \exp\!\left(-e^N/(2N^2)\right).
$$

**Restricted volume and actual exits.** For any deterministic measurable $S$ of volume at most $e^N/2$, replace $A$ by [the volume inside $S$](../../ParticleTimeRegionGauge.lean). Let $U^S$ be its live minimum and $R^S$ count strict records outside $S$. Apply the recurrence to
$$
 W_j=U^S_j-R^S_j+e^N/2.
$$
This process starts below or at $e^N$. A strict record outside $S$ decreases it by at least one. Inside $S$ the same shell estimate applies. The [block proof](../../ParticleTimeRegionBlock.lean) works for $u\le1$, even when $W$ later becomes negative. If the record count through $\lfloor e^{aN}\rfloor$ is at most $e^N/2$, then $W_{k\ell}\ge0$. Hence [`firstHitTime_mesh_region`](../../ParticleTimeRegionWindow.lean) gives, uniformly over these deterministic regions for some $a>0$ and all sufficiently large rows,
$$
 \Pr\!\left(K>e^{aN},\ R^S_{\lfloor e^{aN}\rfloor}\le e^N/2\right)
 \le \exp\!\left(-e^N/(2N^2)\right).
$$
Take [`timeRegion M n`](../../ParticleTimeRegionSpace.lean) to be the union of the closed ball of radius $e^{N/(2d)}$ and the set where $p_\pi\ge e^{-N/2}$. Its volume is $O(e^{N/2})$ by scaling and integration of the density. Use the larger of the exponents in the two estimates. The record count increases with the prefix length. The combined error multiplied by $B_N(C)^2$ vanishes by [`time_free_decay`](../../ParticleTimeFreeCost.lean). This proves the restriction to $E_N(a,C)$.

**Bounding the second moment inside the window.** By independence of the original labels, $\Pr(U_0>e^N)\le\pi\{A\ge e^N\}^N$. Multiplying by $B_N(C)^2$ gives an upper bound of $(e^{2C}N^{2c}\pi\{A\ge e^N\})^N$. This tends to zero under the first tail test. For the second, use the first line of the window alone with $a=2$. A [very late hit](../../ParticleTimeFreeDelay.lean) forces a completed total at most $\exp(-3e^N)$. These [completed totals are strictly positive](../../ParticleShrinkingPosterior.lean), including the live term at event zero. The [initial seed estimate](../../ParticleTimeFreeSeed.lean) bounds its probability by
$$
 \left(2^{T+1}\pi\{|\log L|\ge e^N\}\right)^N+N\exp(-e^N/(2N^2)).
$$
The same squared cutoff is absorbed under the second test.

## What the tail tests miss

These are analytical illustrations. Neither example establishes failure of positive mesh moment convergence.

Take $d=2$, $T=1$, identity proposal covariance and density proportional to $(1+s^2)^{-2}e^{-z^2}$. It is smooth and strictly positive with finite spatial second moment. Put $F(r)=\exp(\exp(r))-e$. For $V(x)=\|x\|^2+F(\|x\|^4)$ the radial theorem applies even though every positive prior moment of $\log(1+|\log L|)$ diverges.

Now take $V(s,z)=s^2+z^2+F(s^4)$. Both potentials have minimum zero and Hessian at least $2I$ by convexity and monotonicity of $F$. For large $s$ the rectangle $|u|\le1$, $|v|\le\tfrac12\exp(\exp(s^4)/2)$ lies in $\{V(u,v)<V(s,z)\}$. Thus $\log A(s,z)\ge \exp(s^4)/2+O(1)$ and $\log|\log L(s,z)|\ge b\exp(s^4)+O(1)$. For either $b=1$ or $b=1/2$, taking $s\ge(\log(4N))^{1/4}$ gives both large-tail events for all large $N$. Their prior probabilities are at least a constant times $(\log N)^{-3/4}$. Since $N^{2c}(\log N)^{-3/4}\to\infty$, neither sufficient test follows from `Model`, even at $d=4b$.

[`meshEnergy_axis`](time-energy.md#an-energy-for-just-one-coordinate) now gives convergence in the anisotropic case by controlling only $z^2$ with the Metropolis ratio. The two tests here are therefore sufficient and can both fail in a case where moments converge.

For arbitrary priors, the [sharper criterion](time-energy.md#the-radius-criterion-for-arbitrary-priors) restricts the integral to delays exponentially larger than the starting radius. The [travel proof](time-travel.md) controls that contribution by following one ancestral line and using separation from later cuts. The [probability estimate](../../ParticleTimeTravelBound.lean) holds under `Model` alone.
