# When is the ideal clock a lower bound?

[Research map](README.md) · [Reflection example](splitting.md) · [Adaptive scale](adaptation.md) · [Earlier clock proof](../../CLOCK_VARIANCE_EXCESS.md)

**E1 and E2 are proved in Lean.** [The marked covariance decomposition](../../ParticleExcess.lean) allows bounded Borel marks at two ordered times. [The clearance corollary](../../ParticleClearance.lean) gives the corresponding covariance limit under the row laws. The general sign criteria remain analytical questions. [E2](../../ParticleE2.lean) identifies the exact coefficient for fixed Gaussian moves. The [earlier Gaussian note](../../CLOCK_VARIANCE_EXCESS.md) gives proofs on paper of strict excess and order $1/a$ for fixed Gaussian proposals.

## The comparison to make

- The positive correction in [Cérou & Guyader (2016), eq. (3.2)](https://arxiv.org/pdf/1408.6366) concerns fixed-fraction static splitting. The committor correction in [Cérou et al. (2019), eq. (2.12)](https://doi.org/10.1137/18M1187477) concerns continuation of Markov trajectories. Neither sign can be imposed on arbitrary static one-slot mutation.
- [Neal & Rosenthal, *Journal of Applied Probability* 2025, Theorem 1 and Corollary 1](https://probability.ca/jeff/ftpdir/effcomppub.pdf#page=15) relate efficiency and quadratic-form order for finite reversible chains. Their antithetic spectral condition permits improvement on iid time averages. Here the response depends on the entire changing sequence of constrained kernels. The [mirror move](splitting.md) beats the ideal **clock** over a range of times without being antithetic for every function.
- [Rudolf & Ullrich (2013), §3.4](https://doi.org/10.1214/ECP.v18-2507) explains positivity for certain Metropolis operators. [Talbot & Prathaban, §§3–4 and Appendix A, December 2026 preprint](https://arxiv.org/pdf/2612.23250) use positivity and a sufficiently rich distance score to test independence at a single replacement. The object below measures dependence relevant to a particular statistic propagated through future selection. One scalar score can vanish even when the kernel retains other information.
- [Cérou, Martel & Rousset, preprint, §3.4, Theorems 3.17–3.19](https://arxiv.org/pdf/2212.04750#page=16) take a large-population variance and study small noise via a large-deviation cost for diffusion splitting. They identify how a poor score can lose logarithmic efficiency. Here the model is fixed, the rare set contracts around the likelihood maximiser and the proposal can become too large. Compare the nested-set stability example in [Dau & Chopin, Proposition 5](https://arxiv.org/pdf/2011.02328) and the [different number of mutations per level](adaptation.md).

## E1. A marked variance identity with a sharp scope

Fix a scheduled product $P_s$ at $r_s=e^{-s}$ as in [A1](thresholds.md). Its factors are prior reversible. Let $C_s$ be the strict cut, $w_s^{b,f}=U_{s,b} C_b f$, $m_b=\mu_b f$ and $h_s^{b,f}=w_s^{b,f}-m_b$ on the live set. For $0\le b\le c<\infty$ and bounded Borel $f,g$, define $m_c=\mu_c g$. The deterministic identity is
$$
\begin{aligned}
 K((b,f),(c,g))
 &:=\mathrm{refreshXiCov}(b,C_b f,c,C_c g)\\
 &=\operatorname{Cov}_{\mu_b}(f,w_b^{c,g})+b\,m_bm_c\\
 &\quad+\int_0^b\left[\langle h_s^{b,f},P_s h_s^{c,g}\rangle_{\mu_s}
             +\langle h_s^{c,g},P_s h_s^{b,f}\rangle_{\mu_s}\right]ds .
\end{aligned}
$$
The two products must both appear. A list of reversible factors need not be self-adjoint in its given order. Preserve [the order in Lean](../../RefreshOperator.lean).

**Proof.** Lean gives [strict support](../../ParticleSupported.lean) and the [lower-time equation](../../ParticleSupportedEquation.lean) for schedules. The [earlier equation](../../RefreshBackwardEquation.lean) integrates in the other time variable. The trace vanishes because every strictly later cut is contained in the current cut. Thus $w_s=C_b f+\int_s^b C_vP_vw_v\,dv$, and $\mu_s w_s=m_b$ by invariance and the derivative of $e^s\pi w_s$. With $D_s=e^s\pi(w_s^{b,f}w_s^{c,g})-m_bm_c$, differentiation gives $D_s'=D_s-m_bm_c$ minus the two inner products. Integrate, then substitute $D_0+\int_0^b D_s\,ds$ from [the definition](../../RefreshBackward.lean). The [integral product rule](../../ParticleProductRule.lean) applies at each position before bounded Fubini. It avoids a common exceptional set across all positions or Borel marks.

**Consequences to separate.**

1. At a common level $b$, the first term is $\operatorname{Cov}_{\mu_b}(f,g)$. Ideal independent refresh has that term plus $b m_bm_c$. If $\langle h,P_s h\rangle_{\mu_s}\ge0$ for bounded centred $h$ a.e. in $s$, the excess matrix is positive semidefinite for any finite mark list at that level. This applies to a reversible move iterated an even number of times, and to a forward sequence followed by its adjoint. For a nonconstant mark, $D_s\to\operatorname{Var}_{\mu_b} f>0$ at the terminal time. A strict holding lower bound **in quadratic forms**, as for the Gaussian walk, would give strictness. A nonzero constant mark uses the [thin collar argument](../../CLOCK_VARIANCE_EXCESS.md#3-why-the-gaussian-metropolis-covariance-is-positive) for $b>0$. Null marks on the constrained prior give zero by positivity and propagation. Equality in the even-power case means the half-walk kills the centred response almost everywhere in time. It need not decorrelate unrelated tests.
2. For $f=g=1$ the boundary covariance vanishes for any two times, so the same positivity premise orders the whole clock matrix. With general marks at **different** times the boundary covariance itself changes. A useful countercheck takes $b=0<c$ and a bounded $g$ centred and nonzero on $\mu_c$. Use $f=C_c g$. The identity kernel gives $w_0^{c,g}=e^c C_c g$. Ideal refresh gives $w_0^{c,g}=C_c g$ because its live mean is zero. The covariance difference with the initial coordinate is $(e^c-1)\pi[(C_c g)^2]>0$ while its initial variance difference is zero. The two-by-two difference has negative determinant. A blanket order on the marked path law would be false.
3. A **separate score theorem** could target the empirical integral $2N^{-1}\sum_{j\le Nb}h_{s_j}^{b,f}(X_{\rm parent})h_{s_j}^{b,f}(Y_j)$ with $s_j=j/N$ and deterministic known responses. Its proposed $L^2$ limit is the diagonal integral in E1. Use the [marked seed and birth conditional law](../../ParticleSeed.lean), take a bounded martingale difference, replace the empirical cut via [`abs_refreshProduct_sub_le`](../../RefreshCutoff.lean#L137) and compare the survivor mean to $\mu_{s_j}$. Check the Riemann limit using the integrated strip estimate. A fitted version must control evaluation at dependent seeds and children. This would price one specific dependence, with no claim about the null distribution of a rank diagnostic.

## E2. The exact rare-threshold coefficient for fixed Gaussian moves

**Proved in Lean.** Import [ParticleExtensions](../../ParticleExtensions.lean) and open `ParticleReview`. Fix the original smooth model, Gaussian proposal covariance $S\succ0$ and attempt count $T\ge1$. The prior and likelihood can have different centres. No covariance alignment is required. For $A_s=\{z<e^{-s}\}$ and the likelihood maximiser $x_*$ (equivalently $M.V(x_*)=0$), define
$$
 \alpha_s(x)=\int_{A_s} q_S(y-x)\min(1,p(y)/p(x))\,dy,\qquad
 \rho_s(x)=(1-\alpha_s(x))^T,\qquad
 D(s)=\exp\left(-2\int_s^\infty[1-\rho_v(x_*)]\,dv\right).
$$
Write $V(b)=\mathrm{xiCov}(M,b,C_b1,b,C_b1)$. [The limit](../../ParticleE2.lean) and [strict bounds](../../ParticleE2Bounds.lean) give
$$
 \boxed{\displaystyle \lim_{b\to\infty} e^{-b} V(b)
       =D(0)+\int_0^\infty e^{-s}D(s)\,ds\ \in(0,2).}
$$

**Take the population limit first.** On row $n$ use the physical $N=n+2$ and `runLaw M.toSamplerData n`. At each fixed $b\ge0$, [three row limits](../../ParticleE2Population.lean) equal $V(b)$. The [iterated limits](../../ParticleE2.lean) multiply those limits by $a=e^{-b}$ and send $b$ to infinity. The cap $H(b)>b$ is fixed with respect to $N$.

| Statistic inside the population limit | Fixed level | Iterated limit |
|---|---|---|
| $N\operatorname{Var}(-\log q_{\lfloor Nb\rfloor})$ using the maximum mass after replacement | `rareClock_population` | `rareClock_iterated` |
| $N\operatorname{Var}(J/N)$ for the first strict clearance index capped at $\lfloor NH(b)\rfloor$ | `rareHit_population` | `rareHit_iterated` |
| $N\operatorname{Var}((1-1/N)^J)/a^2$ at that same index | `rareSurvival_population` | `rareSurvival_iterated` |

The deterministic result is `rareThreshold_limit`. The strict bounds are `rareCoefficient_mem_Ioo`. [Public checks](CheckExtensions.lean) instantiate the formula and a cap of $b+1$. No claim is made for a simultaneous sequence $b_N$, $\delta_N$ or $T_N$.

### How the coefficient arises

For $0\le s\le b$ use the [clock response and holding response](../../ParticleE2Base.lean)
$$
 w_s=U_{s,b}C_b1,\qquad
 u_s(x)=1_{A_b}(x)\exp\!\left(\int_s^b\rho_v(x)\,dv\right).
$$

1. **Separate the rejection path.** For one attempt the accepted part integrates the value at the destination. Rejection retains the seed. For $k$ attempts subtract $(1-\alpha_s)^k f$ explicitly. [Induction on the walk](../../ParticleE2Acceptance.lean) bounds the remaining positive operator on bounded nonnegative measurable $f$ by $k\sup_x\int f(x+e)\,Q_S(de)$. At the first attempt, paths with a later acceptance use the induction bound from either next state. When every later attempt rejects, an acceptance now contributes at most the test at this proposal. This charges the last acceptance even when earlier attempts changed position.
2. **Use the terminal volume.** All $A_b$ for $b\ge1$ lie in one compact sublevel. There the prior density is bounded below by a positive constant. [The translated Gaussian proposal bound](../../ParticleE2Volume.lean) is uniform over every intermediate seed. With $P_v=\rho_v I+J_v$ and $0\le u_v\le e^{b-v}1_{A_b}$ it gives $0\le J_v u_v\le C e^{-v}$. Here and below the model constant includes $T$. It also gives $1-\rho_v(x)\le C' e^{-v}$ for all $v\ge0$ by using the probability bound through time one.
3. **Propagate the error.** The [lower-time equations](../../ParticleE2Equation.lean) use $C_vP_v$ for $w$ and multiplication by $\rho_v$ for $u$. Every earlier cut contains the terminal cut. [Iterating their difference](../../ParticleE2Comparison.lean) gives a lower barrier zero and upper barrier $C(b-s)e^{-s}$, each up to $2e^b(b-s)^k/k!$. Let $k$ tend to infinity at fixed $b$. The [constrained mean](../../ParticleE2Variance.lean) $\mu_s w_s=1$ now gives
$$
 0\le a\,\mu_s(w_s^2-u_s^2)\le 2aC(b-s)e^{-s}.
$$
4. **Average at the peak.** [Exact normalization](../../ParticleE2Integral.lean) gives
$$
 a\mu_s(u_s^2)=e^{-s}\mathbb E_{\pi(\cdot\mid A_b)}
     \left[\exp\!\left(-2\int_s^b(1-\rho_v(X))\,dv\right)\right].
$$
   The strict boundary is proposal-null at each fixed seed and time. This yields [joint continuity](../../ParticleE2Peak.lean) of $\alpha$ and $\rho$. The exponential tail bound gives convergence of the exponent jointly as $b\to\infty$ and $X\to x_*$. The quadratic potential bound places the entire terminal set inside any prescribed neighbourhood of $x_*$ eventually. The displayed expectation therefore tends to $D(s)$.
5. **Keep initialization.** At each fixed $s\ge0$, $a\operatorname{Var}_{\mu_s}w_s\to e^{-s}D(s)$. At zero the strict unit cut retains the whole prior, giving $D(0)$. Extend the birth integrand by zero outside $(0,b)$. The [variance bound](../../ParticleE2Variance.lean) by $e^{-s}$ gives [dominated convergence](../../ParticleE2.lean) over the positive half-line. Both improper integrals are integrable. At zero every proposal passes the mass cut and the prior ratio is positive. Continuity and $T\ge1$ give strict loss of holding probability on a positive interval, hence $0<D(0)<1$. The birth contribution is at most one.

### Checks on the coefficient

[Lean evaluates the scalar formula](../../ParticleE2Benchmarks.lean) at $\rho_s=1$ for pure copying and $\rho_s=1-e^{-s}$ for one attempted prior redraw. The values are $2$ and $(1+e^{-2})/2$ respectively. These are checks on the functional given the holding curve. Neither benchmark is a fixed nondegenerate Gaussian walk.

For the [G0 fixture](../../CLOCK_VARIANCE_EXCESS.md#gaussian-check), the peak acceptance is $(8/9)[1-(1-r)^9]$ at $r=e^{-s}$. [The numerical check](../../numerical/rare_clock.py) integrates this scalar loss and decay in mass with DOP853. A separate radial solve uses the full attempted transition, including accepted paths. It evolves $g=e^{s-b}w_s$ by $(P_s-I)g$ in increasing lag $b-s$, admitting each additional mass cell at its log-mass midpoint. The mesh has 64 cells inside $A_b$ and 64 per unit log mass outside. [Results at both resolutions](../../numerical/rare_clock.csv) give the initial and integrated parts separately.

| $T$ | $D(0)$ | Birth limit | Sum | Full $e^{-b}V(b)$ at $b=8$ | At $b=16$ |
|---:|---:|---:|---:|---:|---:|
| 1 | 0.00654354 | 0.09078630 | 0.09732984 | 0.10065844 | 0.09733287 |
| 4 | 0.00031015 | 0.02308068 | 0.02339083 | 0.02550165 | 0.02339214 |
| 16 | 0.00001925 | 0.00582174 | 0.00584098 | 0.00786880 | 0.00584215 |

Halving the resolution to 32 changes the three full values at $b=16$ by at most $4.3\times10^{-6}$. The mean check is a conservation check for the discretisation. It supplies no numerical error bound. Reproduce from the project root with `python3 -m numerical.rare_clock`. [Regression tests](../../numerical/test_rare_clock.py) include both finite-$b$ pure-copy terms.

**Scope.** A deterministic reflection can stay within a small rank set with probability one. Gaussian covariance scaled to the shell can give proposal density of order $1/r_s$. The uniform forcing bound above need not hold in either setting. [The deterministic isotropic schedule](adaptation.md#target-b-a-quantitative-criterion-for-logarithmic-growth-of-the-clock-variance) has logarithmic backward variance for sufficiently many fixed attempts. The population limit on the new rows remains open.
