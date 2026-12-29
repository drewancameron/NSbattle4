# From raw survivor tuning to variance growth

**[Goal 4 is proved in Lean](../../ParticleRawVariance.lean) · 22 December 2026.** Import `ParticleExtensions` and open `ParticleReview`. The [fixed-horizon weak laws](../../ParticleAdaptiveRaw.lean) now have moment and actual covariance limits under the same assumptions. The [matrix criterion](../../ParticleMatrixGrowth.lean) applies to the deterministic raw oracle. The [iterated growth theorems](../../ParticleRawGrowth.lean) apply to both samplers on their own rows. [Public examples](CheckExtensions.lean) · [Verification](next-session.md#recheck-from-the-project-root)

There are two independent questions.

1. How does the variance of the limiting Gaussian change with the level? This is a deterministic problem about the oracle.
2. Does that variance equal the population limit of the actual scaled variances? For the empirical rule this needs control of large fluctuations on exceptional runs.

The answers meet in the final iterated limit. We can take the population limit separately at each level.

## Common starting point

Use the [smooth model](../../model/Challenge.lean), fixed $T\ge1$, $\kappa>0$, $r_s=e^{-s}$, $\ell_s=r_s^{1/d}$, $A_s=\{z<r_s\}$ and $\mu_s=\pi(\cdot\cap A_s)/r_s$. Write $x_*$ for the minimum of the potential and $p$ for the prior density. Let $B_s=\kappa\operatorname{Cov}_{\mu_s}X$.

Fix $b\ge0$ and a cap $H>b$ before sending $N=n+2$ to infinity. Let $q_b$ and $\tilde q_b$ be the current and revealed cutoffs, $J_b$ the capped count of failures of strict clearance, and $P_b=(1-1/N)^{J_b}$. [`commonRawClockVector`](../../ParticleRawVector.lean) specializes the joint weak law to

$$
\sqrt N\left(-\log q_b-b,\ -\log\tilde q_b-b,\ J_b/N-b,\ P_b/r_b-1\right)
\Rightarrow (G_b,G_b,-G_b,G_b).
$$

Here $G_b$ is centred Gaussian. For $f_b=1_{A_b}$ put
$$
V_T(b)=\operatorname{Var}(G_b)=\texttt{rawXiCov}\ M\ \kappa\ b\ f_b\ b\ f_b.
$$
The physical masses have coefficient $-r_b$ and the absolute survival report has coefficient $r_b$. Keep the actual fallback report on every miss, including in moment calculations.

## I. Growth of the Gaussian variance

### I.1. Identify the deterministic quantity

Specialize [rawBackward](../../ParticleAdaptiveRawCovariance.lean) to $f_b$. At every strictly earlier simplex time the supported response has zero shell trace. Apply [scaleResponse_ordered](../../ParticleScaleResponse.lean) to the schedule $s\mapsto\texttt{gaussianSchedule}\ M\ B_s$ and [scaleClock_covariance](../../ParticleScaleBand.lean) to both covariance terms. This gives $V_T(b)=\texttt{scaleClockVariance}\ S\ b$ with that schedule $S$. [`rawXiCov_strict_unit`](../../ParticleMatrixVariance.lean) proves the identity. [`rawClock_cov`](../../ParticleMatrixRaw.lean) covers either log convention in either slot. Keep the initial variance for $b>0$. At $b=0$ the unit test is constant on the prior and $V_T(0)=0$.

### I.2. Get constants valid for all late times

[scaleBalls](../../ParticleScaleGeometry.lean) already gives
$$
B(x_*,a\ell_s)\subset A_s\subset\overline B(x_*,A\ell_s)
$$
for all sufficiently large $s$. Work where $0<p_-\le p\le p_+$. For each unit vector $u$, the two balls of radius $a\ell_s/4$ centred at $x_*\pm(a\ell_s/2)u$ each have $\mu_s$-mass at least a common $\eta>0$ since $\ell_s^d=r_s$. Choose the ball opposite the projected mean relative to $x_*$. Its entire projection lies at distance at least $a\ell_s/4$ from the mean. For the upper bound centre the second moment at $x_*$. Thus [`oracleCov_lateBand`](../../ParticleMatrixRawBand.lean) and [scaling by $\kappa$](../../ParticleMatrixRaw.lean) give
$$
\kappa c_0\ell_s^2 I\preceq B_s\preceq \kappa C_0\ell_s^2 I,
\qquad c_0=\eta(a/4)^2,\quad C_0=\max(c_0,A^2).
$$
The earlier [fixed-horizon band](../../ParticleAdaptiveRawBand.lean) can depend on $H$.

### I.3. Prove three one-attempt estimates

Now take any Borel measurable covariance curve with $c\ell_s^2 I\preceq B_s\preceq C\ell_s^2 I$ for $s\ge s_0$, $0<c\le C$. Increase $s_0$ to enter the ball comparison. Write $K_s$ for one constrained Metropolis attempt, $g_B$ for the centred Gaussian density and $D=2A$. All constants here must work independently of $b$ and $T$.

- **[Minorization](../../ParticleMatrixMinorization.lean).** For $x,y\in A_s$, $g_{B_s}(y-x)\ge (2\pi C)^{-d/2}\exp(-D^2/(2c))/r_s$. Acceptance is at least $p(y)/p_+$. Thus $K_s(x,dy)\ge\epsilon\mu_s(dy)$ for a common $\epsilon>0$. Lean compares the narrower isotropic Gaussian to $N(0,B_s)$ by [density domination](../../ParticleAdaptiveDensity.lean).
- **[Rejection](../../ParticleMatrixRejection.lean).** For standard Gaussian $Z$, $\|B_s^{1/2}Z\|\ge\sqrt c\ell_s\|Z\|$. An increment larger than the diameter must be rejected. The holding probability is at least $\delta_0=\Pr(\|Z\|>D/\sqrt c)>0$, which tends to one as $c$ grows. For the mixing criterion `matrixRejects` uses $\min(\delta_0,1/2)$. Separately, `matrixRejects_large` allows any prescribed floor strictly between zero and one for all sufficiently large $c$.
- **[Accepted quadratic form](../../ParticleMatrixAccepted.lean).** The off-diagonal integral has kernel $1_{A_s}(x)1_{A_s}(y)\min(p(x),p(y))g_{B_s}(y-x)/r_s$. Write the minimum as an integral over common density superlevels. On each superlevel express the Gaussian increment as the difference of two independent $N(0,B_s/2)$ draws. [Convolution](../../ParticleMatrixConvolution.lean) gives an integral of squares. Justify the signed interchanges first using bounded tests and the finite accepted mass. The holding probability alone would leave the sign of this term unresolved.

[Choose the constants](../../ParticleMatrixGrowth.lean) so $\delta=\min(\delta_0,1/2,1-\epsilon)$. Use [contraction](../../ParticleScaleCovariance.lean), [energy](../../ParticleScaleEnergy.lean) and [powers](../../ParticleScalePowers.lean). For centred bounded $h$ in $L^2(\mu_s)$,
$$
\lambda\|h\|_2^2\le\langle h,K_s^T h\rangle\le\rho\|h\|_2^2,
\qquad \lambda=\delta^T,\quad \rho=(1-\epsilon)^T.
$$
The power uses the same kernel for all attempts at one time. No commutation across times is required.

### I.4. Reuse the scalar comparison

For $w_s=U_{s,b}f_b$, put $h_s=w_s-1$ on $A_s$, $v_s=\mu_s(h_s^2)$ and $a_s=\langle h_s,K_s^T h_s\rangle_{\mu_s}$. The [existing identity](../../ParticleScaleBand.lean) for measurable reversible schedules gives $\mu_s w_s=1$,
$$
v_b=0,\qquad v'_s=v_s-1-2a_s\quad\text{a.e.},\qquad
V_T(b)=v_0+\int_0^b v_s\,ds=b+2\int_0^b a_s\,ds.
$$
For $s\ge s_0$ the [reverse-time comparison](../../ParticleScaleComparison.lean) bounds $v_s$ between $F_\lambda(b-s)$ and $F_\rho(b-s)$, where $F_x(u)=\int_0^u e^{(2x-1)y}\,dy$. If $\rho<1/2$, $v_{s_0}$ stays bounded and $|a_s|\le v_s$ controls the fixed early interval. Apply [scaleGrowth](../../ParticleScaleGrowth.lean) to get
$$
1<\frac1{1-2\lambda}\le\liminf_{b\to\infty}\frac{V_T(b)}b
\le\limsup_{b\to\infty}\frac{V_T(b)}b\le\frac1{1-2\rho}.
$$
[`matrixGaussian_growth`](../../ParticleMatrixGrowth.lean) proves these bounds. Keep the constants when [changing the attempt count](../../ParticleMatrixAttempts.lean). The squeeze sends both inner quantities to one as $T\to\infty$. Separately, at fixed $T$ choose a rejection floor $\delta_*<1$ with $\delta_*^T>1/2$. [`matrixGaussian_large`](../../ParticleMatrixGrowth.lean) uses [`scaleExponentialGrowth`](../../ParticleScaleLower.lean) once the lower scale is sufficiently large. For the raw oracle this holds for all sufficiently large $\kappa$. The intermediate case $\lambda\le1/2\le\rho$ need not have its rate determined by these bounds.

## II. Actual moments on raw rows

### II.1. Moment bounds on each fixed horizon

On the oracle rows [agreement is deterministic](../../ParticleAdaptiveRawRows.lean), so the clipped oracle moment results can be restated directly. For the empirical rule, let $E_N$ be the event of [any activation](../../ParticleAdaptiveRawActivation.lean) through the fit at $k=\lfloor NH\rfloor$. The weak convergence proof gives $\Pr(E_N)=o(1)$. For a centred, root-$N$ vector or path $Y_N$ on the raw row, it suffices to prove
$$
\mathbb E[\|Y_N\|^q 1_{E_N}]\longrightarrow0.
$$
Use the maximum over the finite coordinates and the supremum over the full fixed time interval for paths. The clipped term already has higher moments. Taking $q=2$ gives the bias and covariance comparison. A uniform bound at any order above $q$ suffices by Hölder. For bounded unscaled reports the crude estimate costs $N^{q/2}\Pr(E_N)$, and the prior has only a second-moment assumption. Very large observations can affect the initial survivor covariance. Logarithms also lack a deterministic bound.

[`raw_moments`](../../ParticleRawMoments.lean) gives row-uniform bounds at every positive integer order for the path suprema and each fixed report. The estimates below leave large covariance eigenvalues unrestricted. [`RawBand.physical_gap`, `polygon_gap` and `report_gap`](../../ParticleRawAgreement.lean) give convergence of the differences in every such row $L^q$ by Hölder on $E_N$.

### II.2. Work with a temporary lower bound only

For fixed $m>0$ use the ordinary survivor fit $B=\kappa\widehat\Sigma$ if $B\succeq mI$ and $mI$ otherwise. Preserve the fresh order, all $N-1$ survivors with multiplicity, divisor $N-1$, the uniform seed, and the frozen fit for the $T$ attempts. This [auxiliary rule](../../ParticleFloorRule.lean) is used only in the proof. The [raw sampler](../../ParticleAdaptiveRawRule.lean) keeps identity fallback at singularity.

Fix a desired integer moment order $q\ge1$. Pick $0<\theta<1$ with $q\theta<2/(d+2)$ and put $W(x)=p(x)^{-\theta}$. Hölder applied to $((1+\|x\|^2)p(x))^{1-q\theta}(1+\|x\|^2)^{-(1-q\theta)}$ gives [integrability](../../ParticleFloorIntegrable.lean) of $W^q$. For any physical cut and any $B\succeq mI$, write $K$ for one attempt. For $0\le f\le1$, $a=\pi f$, [the kernel bounds](../../ParticleFloorKernel.lean) give
$$
K W^q\le 2 W^q,\qquad
K f(x)\le f(x)+\min(1,C_m a/p(x))
\le f(x)+C_m^\theta a^\theta W(x).
$$
The first inequality uses $\min(1,t)t^{-q\theta}\le1$ for the density ratio $t=p(y)/p(x)$. The second uses the uniform proposal density ceiling and acceptance at most $p(y)/p(x)$. Iterating gives $K^T f\le f+C_{m,T}a^\theta W$.

Let $R_k(f)$ sum the initial $N$ values and the first $k$ birth values, divided by $N$. Conditional on the history and fresh order, the seed average of any nonnegative test is at most $NR_k(f)/(N-1)$. For $w=\min(W^q,L)$ the iteration gives $K^T w\le2^T w$ by combining the weight estimate and the constant bound. Thus $\mathbb E R_{k+1}(w)\le(1+2^T/(N-1))\mathbb E R_k(w)$. [`floorWeight_history`](../../ParticleFloorHistory.lean) gives a uniform $L^q$ bound on $R_J(W)$ by Jensen for $J=\lfloor NH\rfloor+1$. The proof uses the bounded [birth identity](../../ParticleAdaptiveBirth.lean) for $w$, then Fatou’s lemma to remove truncation.

### II.3. Replace the two uses of an upper covariance bound

**Historical and innovation maxima.** Let $P_k(f)$ be the prior mean plus the sum of the first $k$ conditional birth means divided by $N$, each conditional on the history and the fresh order. For $L$ fixed deterministic tests $0\le f_i\le4$ with $\pi f_i\le a$, put $h=\log(3L)+q$. The [positive majorant](../../ParticleFloorMax.lean) satisfies
$$
R_k(f_i)+P_k(f_i)\le Y_N\quad(k\le\lceil NH\rceil),\qquad
\|Y_N\|_q\lesssim a^\theta+h/N .
$$
The [two-sided Bernstein bound](../../ParticleFloorBernstein.lean) controls the whole family and all prefixes, including initialization. Use tilt $1/16$. The variance sum is bounded by $4NP_k$. Thus $R_k\le 2P_k+16U/N$ with $\|U\|_q\lesssim h$. The birth increment in $P_k$ is at most $(R_k(f_i)+C_{m,T}a^\theta R_J(W))/(N-1)$. [Discrete Grönwall](../../ParticleFloorBudget.lean) now controls $P_k$ and hence $R_k$. This argument also bounds the interpolated source of every measurable residual $0\le g\le f_i$ by $\sqrt N\,Y_N$ on the same trajectory.

For $|g_i|\le2$ with $\|g_i\|_{L^2(\pi)}\le\sigma$, apply the majorant to $g_i^2$. The maximum predictable variance sum divided by $N$ has $L^q$ norm $O(\sigma^{2\theta}+h/N)$. Applying the crossing bound with one deterministic tilt $t$ gives $O(t(N\sigma^{2\theta}+h)+h/t)$ for the unnormalized maximum. Optimize and divide by $\sqrt N$. [`floorFamilyBounds`](../../ParticleFloorSource.lean) gives $O(\sigma^\theta\sqrt h+h/\sqrt N)$, uniformly over finite deterministic families. This uses only the stated moment of $W$.

**Brackets for large matrices.** A [walk family](../../ParticleFloorWords.lean) can have a pointwise error with small prior $L^2$ norm. The [determinant bound](../../ParticleFloorDet.lean) is $\det B\ge m^{d-1}\|B\|_{\rm op}$. Until the first acceptance the seed stays at $x$. For $\beta=1/(2(d+2))$ and a suitable integer $n_0$, [`floor_walk_tail`](../../ParticleFloorTail.lean) bounds the difference from the identity for every cut and unit test when $\|B\|_{\rm op}>(j+1)^{n_0}$ by
$$
C p(x)^{-\beta}/\sqrt{j+1}.
$$
One representative suffices outside this radius. Inside use [a polynomial grid](../../ParticleFloorMesh.lean) and the Gaussian variation estimate with the same lower spectral bound. The [combined error](../../ParticleFloorFamily.lean) is bounded by an $L^2(\pi)$ envelope times $(j+1)^{-1/2}$ and tends to zero at every seed. This gives a countable determining family for measurability. [Word brackets](../../ParticleFloorBrackets.lean) retain the outer strict cut and propagate errors by prior contraction.

**Close the estimates.** Take an [integer stride](../../ParticleFloorStride.lean) $s\theta\ge1$ and use levels $(j+1)s$ of the dyadic brackets. At depth $k$ the log count is at most $C_s(k+1)^2(j+1)$ for each fixed leaf count. [Chain the innovations](../../ParticleFloorChain.lean) through $j=\lceil\log_2 N\rceil$. The links cost $O(2^{-j}\sqrt h+h/\sqrt N)$, now with $h$ determined by the link count. The terminal width has prior mean at most $2^{-js}$, so the positive remainder costs $O(\sqrt N\,2^{-j}+h/\sqrt N)$. The terms involving $(1+\log N)^2/\sqrt N$ are bounded uniformly in $N$.

Use $N^s$ equal prior-mass bins for [ties](../../ParticleFloorBin.lean). The maximum historical atom times $\sqrt N$ is bounded in $L^q$. [`floor_source_uniform`](../../ParticleFloorMoment.lean) gives at most quadratic growth in $k$. The [factorial recursion](../../ParticleFloorOrbitMoment.lean) and [cutoff comparison](../../ParticleFloorCutoff.lean) then control centred root-$N$ records, strict cuts and the current cutoff. Repeat for each fixed $q$, allowing $\theta$ to change.

### II.4. Remove the lower bound

Choose a ball about the minimum inside $\{z<r_H/2\}$. A [finite cover](../../ParticleFloorSurvivors.lean) of its closure supplies small balls such that for any unit direction and projected mean, some ball lies inside the strict region and at a projected distance at least $R>0$ from that mean. For each $D$ the probability that any ball has fewer than $\eta N$ initial labels is $O(N^{-D})$, using high moments of bounded indicators. If every pre-birth cutoff is at least $r_H/2$, these labels survive every deletion, even with tied victims. The survivor quadratic form is then at least $\eta R^2$ in every unit direction. Fix a positive floor depending only on the model, $H$ and $\kappa$ before choosing the moment order.

[`floor_failure_rate`](../../ParticleFloorFailure.lean) uses the high cutoff moments to handle the remaining event. [Common-noise induction](../../ParticleFloorRule.lean) through birth $\lfloor NH\rfloor+1$ yields [`raw_floor_agreement_rate`](../../ParticleFloorRaw.lean) with that single floor for every $D$. On the exceptional event the bounded observations cost at most $O(\sqrt N)$ after scaling. This [removes the floor](../../ParticleFloorRemove.lean) for records, cuts and current mass. The rate concerns loss of the lower bound only. The original two-sided activation event still needs only $o(1)$ probability.

### II.5. Control logs and reports, then transfer moments

Write $D_x=\|x-x_*\|$. For a centred Gaussian increment $Z$ of arbitrary covariance and $D_x>0$,
$$
\Pr(D_{x+Z}<tD_x)\le C t,\qquad 0<t\le1/2.
$$
[Project along the displacement](../../ParticleFloorEscape.lean). The scalar increment must lie in an interval of length $2tD_x$ at distance at least $D_x/2$ from zero. Monotonicity of the normal density bounds it there by $2/D_x$. Rejection retains $x$. Combine [the walk bound](../../ParticleFloorWalk.lean) with the ball comparison and count historical observations below successively smaller ranks. A terminal cutoff below a rank forces all $N$ live labels into that region. For $K=\lfloor NH\rfloor$ and $Y=-\log q_H$, [`gaussian_terminal_moment`](../../ParticleFloorLog.lean) uses
$$
\Pr\{Y>(1+KTd)(C+2H+1+T+v)\}\le e^{-v}\quad(v>0).
$$
This gives $\|Y\|_q=O(N)$ uniformly over measurable covariance fits.

On the raw row let $U$ be the supremum of the absolute scaled current cutoff error and $\rho=r_H/2$. When $q_H<\rho$, $U\ge\sqrt N\,\rho$, so
$$
Y\le-\log\rho+\rho^{-2}(Y/N+U)^3.
$$
The same bound holds when $q_H\ge\rho$. Using order $3q$ gives [uniform terminal log moments](../../ParticleFloorClock.lean). Taylor estimates and the one-event lag give both centred root-$N$ clocks, with the revealed cutoff initially one. [The path bound](../../ParticleFloorPhysical.lean) includes the polygon on the same horizon. This argument requires no inverse-mass moment estimate.

For bounded reports, the exceptional rows cost at most $O(\sqrt N)$ after scaling. On success the [strict count](../../ParticleAdaptiveHit.lean) brackets the hitting time within a constant times the uniform cutoff error plus $1/N$ of $b$. The marked live mean equals the historical strict cut at that time. Use the uniform record estimate and the Lipschitz fluid centre in time. The product survival follows from the deterministic exponential approximation. For each fixed $b<H$ a miss forces a cutoff error of at least $r_b-r_H$. Retain the fallback values. This supplies the higher moments needed in II.1 without a new Gaussian approximation.

[The report transfer](../../ParticleFloorTransfer.lean) uses weak convergence and uniform integrability of every monomial. For physical paths, a fourth-moment bound on the original activation event gives an $L^2$ comparison, with all higher moments available on both rows. [`commonRawGaussianRecordPathLaw_with_moments`, `commonRawGaussianPhysicalPathLaw_with_moments` and `commonRawGaussianReportLaw_with_moments`](../../ParticleRawVariance.lean) give one law per list for both samplers. [Fixed records](../../ParticleRawRecordMoments.lean) and [physical observations and polygons](../../ParticleRawPhysicalScale.lean) have scaled bias and actual covariance limits uniformly in the time arguments. Threshold reports use fixed levels.

## III. Assemble the result

Write $v=(1,1,-1,1)^\top$. At each fixed $b$, [`raw_clockMatrix`](../../ParticleRawVariance.lean) gives the following limit on each sampler.
$$
N\operatorname{Cov}\left((-\log q_b,-\log\tilde q_b,J_b/N,P_b/r_b)^\top\right)
\longrightarrow V_T(b) vv^\top.
$$
[`raw_clockCovariance`](../../ParticleRawVariance.lean) and [`rawOracle_clockCovariance`](../../ParticleRawMatrix.lean) also include the historical record on $f_b$ as a fifth coordinate with positive sign. [`rawClockVariance_population`](../../ParticleRawGrowth.lean) gives the five variance limits. Use `.empirical` or `.oracle` and any deterministic cap $H(b)>b$ at every nonnegative level.

1. Take $N\to\infty$ separately at each fixed $b$.
2. At the given $T$ use `rawClockVariance_growth` when $(1-\epsilon)^T<1/2$. At each sufficiently large fixed $T$, [`rawClockRatio_eventually`](../../ParticleRawGrowth.lean) bounds the liminf and limsup as $b\to\infty$ by the constants in I.4. At each fixed $T$, sufficiently large $\kappa$ instead gives the exponential lower bound of `rawClockVariance_large`.
3. With $\kappa$ fixed, `rawClockRatio_ideal` sends both ratios to one as $T\to\infty$ last. The attempt index $k$ represents $T=k+1$.

The variance bounds here leave open a ratio limit at each fixed $T$ and a simultaneous limit for $b_N$ or $T_N$. [Later project goals](next-session.md#next-goals) are separate.
