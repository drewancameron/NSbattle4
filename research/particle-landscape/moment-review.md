# Posterior fit and clearance moments

[Proof review](proof-review.md) · [Current inference theorems](inference.md#posterior-contrasts-at-the-strict-stop) · [Fixed-level count](boundaries.md#moderate-deviation-bounds)

**28 December update.** The [fixed-level clearance result](../../ParticleTimeTrapClearance.lean) is proved for the [ridge family](time-ridge.md). The alternative construction below and the posterior fit claims are analytical proposals from 24 December.

Two questions concern exceptional runs under the [smooth model](../../Challenge.lean#L62). For posterior fits there is also a promising positive theorem that covers every pair of nonsingular Gaussian prior and quadratic Gaussian likelihood, including different centres and correlated covariances.

| Quantity | Current Lean result | Proposed next result |
|---|---|---|
| Posterior mean of a bounded mark | [Actual covariance and fitted pivot](../../ParticleLatePosteriorJoint.lean) | Keep the existing assumptions. The reported ratio stays bounded. |
| Unmodified scaled G3 posterior variance | [Convergence in probability](../../ParticleG3Posterior.lean), [integer moment order $p$ under inverse moment $2p+1$](../../ParticleModeratePosterior.lean) | One positive inverse moment should suffice for every fixed integer $p$. The unrestricted mean can be infinite. |
| First strict count $J$ at a fixed level $b_0>0$ | [Almost sure clearance on each row](../../ParticleModerateClear.lean) and [moderate deviations](../../ParticleModerateLaw.lean) | Every positive moment can be infinite, even after dividing by $N^2$. |

## A single smooth model for both failures

Here “Gaussian walk” specifies the proposal. The prior in G5.1 may be any everywhere positive $C^2$ density with finite second moment. Its supremum need not be finite.

Take $d=2$, $V(x,y)=x^2+y^2$, $b=1$, $S=I$ and $T=1$. Use the prior density
$$
 p(x,y)=C\exp\{x^2-\sqrt{1+x^2}-e^{2x^2}y^2\}.
$$
The change of variable $u=e^{x^2}y$ gives a joint density proportional to $\exp(-\sqrt{1+x^2})\exp(-u^2)$ in $(x,u)$. This proves normalizability and all polynomial moments since $|y|\le |u|$. Smoothness, pointwise positivity and the uniform Hessian bound on $V$ hold. No positive inverse moment of $L=\exp(-V/2)$ is finite.

For large $R$ use the set
$$
 B_R=\{R\le x\le R+1,\ |y|\le e^{-x^2}\},\qquad
 l_R=e^{-((R+1)^2+1)/2},\qquad u_R=e^{-R^2/2}.
$$
Then $\pi(B_R)\ge c e^{-R}$ by the same substitution, $l_R\le L\le u_R$ there, and $\inf_{B_R}p\ge c e^{R^2-R}$. At any cutoff the probability of an acceptance from $w\in B_R$ is bounded by
$$
 \int q_S(v-w)\min(1,p(v)/p(w))\,dv
 \le \|q_S\|_\infty/p(w) \le C_1 e^{-R^2+R}=:\eta_R .
$$
The strict likelihood test can only reduce this probability. This uses the physical seed in [the conditional birth law](../../MetropolisBirth.lean). After rejection the child stays in $B_R$. The argument allows the deletion order to select any of the tied minima.

### Fixed-level clearance

Fix $N\ge2$ and $b_0>0$ before sending $R$ to infinity. All points of $B_R$ have rank at least $e^{-b_0}$ for large $R$. Initialize all labels there and require rejection for $m_R=\lfloor e^{R^2/2}\rfloor$ successive births. Conditional on this initialization, the event has probability at least $(1-\eta_R)^{m_R}\to1$ by conditioning successively at each deletion. Every label stays in $B_R$. Using [almost sure clearance](../../ParticleModerateClear.lean) to remove the null miss convention in [`firstStrictCount`](../../ParticleModerateHitCount.lean), for each $s>0$,
$$
 \mathbb E[(J/N^2)^s]\ \ge\ (m_R/N^2)^s(c e^{-R})^N(1-\eta_R)^{m_R}
 \longrightarrow\infty .
$$
This concerns a fixed row, with the tail threshold increasing. The moderate deviation theorem takes $N$ to infinity at prescribed thresholds. [`gaussian_clearance_bound`](../../ParticleModerateClearBound.lean) controls time spent below a fixed outer rank $u<1$. The example spends its long wait above $u$.

### The posterior fit at the first strict evidence stop

Fix a bounded continuous mark $0\le f\le1$ equal to one in a ball about the origin and zero outside a larger ball. Write $L_*>0$ for a lower likelihood bound on the smaller ball. Fix $N\ge4$ and any $\delta>0$. Let $\widehat Z$ be the completed evidence, $\widehat\theta$ the completed posterior mean and $S_i$ the [posterior score](../../ParticleLatePosteriorScore.lean) at the strict hit $K$. The following exact identity is the reason the example works. Average the two scores using [`sum_totalScore`](../../ParticleG3Total.lean), then cancel the completed numerator against $\widehat\theta\widehat Z$.
$$
 \frac1N\sum_i S_i =
 \frac{\widehat\theta\,\overline L_0-\overline{Lf}_0}{\widehat Z},
 \qquad
 \widehat V=\frac1N\sum_i S_i^2\ge
 \left(\frac1N\sum_i S_i\right)^2 .
$$
Here both bars denote **initial** empirical means. The fit uses an uncentred Gram of the corrected scores. Subtracting their empirical average again would change the estimator.

1. Put one designated label in the small ball and all others in $B_R$. At every birth require the chosen parent to belong to $B_R$ and its proposal to be rejected. The unique high label survives. Among the $N-1$ survivors exactly $N-2$ are eligible for this event. For any $m$ the resulting run has probability at least
   $$
   c_0(c e^{-R})^{N-1}\,[\alpha_N(1-\eta_R)]^m,\qquad
   \alpha_N=(N-2)/(N-1).
   $$
2. Take $m=\lceil N\log((1+\delta)/(\delta l_R))\rceil+1$. At $m$ the live remainder is at most $v_m=e^{-m/N}$, while the dead total is at least $(1-v_m)l_R$. Thus $v_m<\delta(1-v_m)l_R$ and $K\le m$. The extra event covers equality. Every deletion through $K$ has mark zero. Hence $\widehat Z\le(1+\delta)u_R$ and $0\le\widehat\theta<\delta/(1+\delta)$ by the strict test after replacement.
3. The absolute initial numerator in the score identity is at least $L_*/[N(1+\delta)]-u_R$. For all large $R$ this yields $\widehat V\ge c_{N,\delta}e^{R^2}$. Combining with the probability bound gives
   $$
   \mathbb E[\widehat V]\ge
   \exp\left[\left(1-\frac N2\log\frac{N-1}{N-2}\right)R^2-O_{N,\delta}(R+1)\right].
   $$
   The coefficient is positive even at $N=4$, since $\log(1+x)<x$ for $x>0$ and $N/(2(N-2))\le1$. Also $m\eta_R\to0$.

Consequently the nonnegative fit has infinite expectation on each such row. The same model and mark apply along **any** positive sequence $\delta_N$, by fixing the row and its tolerance first. No sum over disjoint $B_R$ is necessary. This does not affect the [capped fit](../../ParticleModeratePosterior.lean), weak limits, or the actual variance of the bounded posterior estimate.

**Lean order.** Start with the score identity for arbitrary marks and indices. Prove the two event lower bounds abstractly for a measurable bad region with known prior mass, likelihood bounds and a rejection bound. Instantiate the density last, using one-dimensional integration in $y$. State failure as `¬ Integrable`, `¬ MemLp` or infinite `lintegral`. A real Bochner integral defaults to zero for nonintegrable functions.

## A weaker sufficient condition for the original fit

**Proposed theorem.** If $\int L^{-\alpha}d\pi<\infty$ for *some* $\alpha>0$, every fixed positive integer order in [`FitLp`](../../ParticleModerateFitLimit.lean) should follow for the original scaled fit wherever the existing consistency theorem applies. Large enough $N$ may depend on the requested order. For a Gaussian prior with covariance $\Sigma_\pi$ and Gaussian likelihood with covariance $\Sigma_L$, choose $\alpha>0$ small enough that $\Sigma_\pi^{-1}-\alpha\Sigma_L^{-1}$ is positive definite. The centres only affect the linear and constant terms in the exponent.

The useful strengthening is a lower-tail bound for **every completed denominator at once**. Write $T_k$ for the completed evidence and fix small $y>0$. Let $D=\{L\le\sqrt y\}$ and use the [original kernel envelope](../../KernelComparison.lean) $H=(I+K_1)^T1_D$ where $K_1$ is one attempt at full mass. It satisfies $H\ge1_D$, $\pi H=2^T\pi(D)$ and $P_q1_D\le H$ at every cutoff $q$.

1. Call an initial label good if $H\le1/2$. Its likelihood exceeds $\sqrt y$. The bad probability is at most $2^{T+1}\pi(D)\le C y^{\alpha/2}$. Except with probability at most $2^N(C y^{\alpha/2})^{N/2}$, at least half of the initial labels are good.
2. Put $j=\lfloor N\log(1/y)/4\rfloor$. The count with likelihood above $\sqrt y$ is nondecreasing. For $k\le j$, the live remainder alone is at least $y^{3/4}/2>y$ on good initialization. If all labels are above the threshold at $j$, the total at **every** $k>j$ is at least $v_j\sqrt y$ by summing the later widths and remainder.
3. Thus a small denominator requires a low label still present at $j$. While any low label remains, the victim is low and the original good labels are still available. Conditional on the new deletion order, a high birth has probability at least $1/4$. If $B_i$ counts high births by event $i$, iterate the conditional expectation of $2^{-B_i}$ times the indicator of good initialization and a remaining low label. Each step has factor at most $7/8$. On survival $B_j\le N$. This costs at most $2^N(7/8)^j$.

Together these give $\Pr(\inf_k T_k<y)\le C_2^N y^{c_2N}$ for small fixed $y$, with $c_2>0$. Pick $y_0$ so $C_2 y_0^{c_2}<1$. Integrating the bound below $y_0$ yields eventual uniform inverse moments of any fixed order. A dyadic sum also suffices.

For a bounded mark, multiply the [posterior score representation](../../ParticleLatePosteriorControl.lean) by the observed denominator. Then $T_k^2\widehat V_k$ is a signed-mark Gram with a uniformly bounded, data-dependent mark $L(f-\widehat\theta_k)$. Apply [`gram_lp`](../../ParticleModerateFitBound.lean) at order $4p$ and Hölder with the inverse moment of order $8p$ to bound $\widehat V_k$ in $L^{2p}$. [`PosteriorConsistent.lp`](../../ParticleModerateFitLimit.lean) finishes, and [`FitLp.relative`](../../ParticleModeratePosteriorRelative.lean) handles positive limiting variance. This avoids requiring an estimate on every small row.

The lower-tail argument also has a [scheduled envelope](../../RefreshEnvelope.lean) for fixed invariant factors. Start with the original walk to use the existing posterior APIs. The example establishes a failure of the unrestricted claim. Necessity of a positive inverse moment for each model is a separate question.
