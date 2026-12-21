# When is the ideal clock a lower bound?

[Research map](README.md) · [Reflection example](splitting.md) · [Adaptive scale](adaptation.md) · [Earlier clock proof](../../CLOCK_VARIANCE_EXCESS.md)

**The E1 identity is proved in Lean.** [The marked covariance decomposition](../../ParticleExcess.lean) allows bounded Borel marks at two ordered times. [The clearance corollary](../../ParticleClearance.lean) gives the corresponding covariance limit under the row laws. The sign criteria below and E2 remain analytical questions. The [earlier Gaussian note](../../CLOCK_VARIANCE_EXCESS.md) gives proofs on paper of strict excess and order $1/a$ for fixed Gaussian proposals.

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

**Target.** Use only the original smooth model and original fixed Gaussian proposal covariance $S\succ0$, $T\ge1$ fixed. No alignment of prior, potential or proposal is required. For $A_s=\{z<e^{-s}\}$ and the unique maximiser $x_*$ define
$$
 \alpha_s(x)=\int_{A_s} q_S(y-x)\min(1,p(y)/p(x))\,dy,\qquad
 \rho_s(x)=(1-\alpha_s(x))^T,\qquad
 D(s)=\exp\left(-2\int_s^\infty[1-\rho_v(x_*)]\,dv\right).
$$
Write $V(b)=\mathrm{xiCov}(M,b,C_b1,b,C_b1)$. Seek
$$
 \boxed{\displaystyle \lim_{b\to\infty} e^{-b} V(b)
       =D(0)+\int_0^\infty e^{-s}D(s)\,ds\ \in(0,2).}
$$
In Lean this is a `Tendsto` at `atTop` of a deterministic real function. By the compiled clock moments this takes $N\to\infty$ at **each fixed $b$ first** for $N\operatorname{Var}(-\log q_{\lfloor Nb\rfloor})$. With A1 it also applies to $N\operatorname{Var}(A_b^N)/a_b^2$. It makes no joint assertion for $b=b_N$, $\delta_N$ or $T_N$. The factor at time zero is essential.

**Proposed proof.** Write $a=e^{-b}$ and $w_s=w_s^{b,1}$ for $0\le s\le b$. Its support, lower-time equation, $0\le w_s\le e^{b-s}$ and $\mu_s w_s=1$ are the inputs in [the earlier calculation](../../CLOCK_VARIANCE_EXCESS.md). Write $P_v=\rho_v I+J_v$, splitting off the path of all rejections. $J_v$ is a positive subkernel for paths with at least one acceptance. Define
$$
 u_s(x)=1_{A_b}(x)\exp\!\left(\int_s^b\rho_v(x)\,dv\right).
$$
This solves the same equation using only the holding term. A path with an acceptance ending inside $A_b$ had a proposal in $A_b$ at its last acceptance. Each attempt, even from a random intermediate position, has conditional probability at most $\|q_S\|_\infty\operatorname{Leb}(A_b)$ of proposing there. The compact sublevel and positivity of the prior give $\operatorname{Leb}(A_b)\le C a$ for large $b$. Hence $J_v u_v\le C T e^{-v}$ uniformly in the seed and in $v\le b$. The existing [spatial envelope](../../SpatialEnvelope.lean) and [atom formula](../../CopyMultiplicity.lean) are useful inputs. Check the subtraction of the all-rejection term explicitly. The cruder $P_v f\le f+\text{const}\int f$ alone loses the required coefficient.

Subtract the integral equations. The forcing in $w_s-u_s$ is $\int_s^b C_v J_v u_v\,dv$ and its propagator is $C_vP_v$. Positivity and the ordered-series bound give
$$
 0\le w_s-u_s\le C T\int_s^b e^{v-s}e^{-v}\,dv=CT(b-s)e^{-s}.
$$
Since $\mu_s w_s=1$, the error when replacing $a\mu_s(w_s^2)$ by $a\mu_s(u_s^2)$ is bounded by $2aCT(b-s)e^{-s}$. For the holding part there is an exact identity
$$
 a\mu_s(u_s^2)
 =e^{-s}\mathbb E_{\pi(\,\cdot\,|A_b)}
    \left[\exp\!\left(-2\int_s^b(1-\rho_v(X))\,dv\right)\right].
$$
The sets $A_b$ contract to $x_*$. For fixed $v$ the acceptance probability is continuous at the peak by Gaussian integration. The uniform tail $1-\rho_v(x)\le CT e^{-v}$ at late $v$ follows by the same volume bound, so the expectation tends to $D(s)$. Extend the variance integrand by zero beyond $b$ and use $a\operatorname{Var}_{\mu_s} w_s\le e^{-s}$. Dominated convergence in the initial and integrated terms gives the proposed coefficient. The finite integral and strictly positive acceptance at the peak give the strict bounds. This route avoids a spectral theorem and even the clock-excess identity. Dependence following a successful move still matters at every *fixed* threshold.

**Tests.** In the pure-copy benchmark the coefficient is two. For attempted iid prior redraw with $T=1$, $\rho_s=1-e^{-s}$, giving $(1+e^{-2})/2$ by direct integration. This case uses the prior mass of $A_b$ to bound a redraw, independently of the Gaussian volume bound. For G0 the one-attempt acceptance at the peak is $(8/9)[1-(1-r)^9]$, $r=e^{-s}$, by radial Gaussian integration. Midpoint quadrature of the proposed coefficient gives approximately 0.097330, 0.023391 and 0.005841 for $T=1,4,16$. This checks the scalar integral only. An independent comparison with a tail-resolving response solver would be a stronger test. The existing fixed-grid clock solver may miss $A_b$ for very large $b$.

~~~python
from math import exp
for n in (4096, 65536):
    for T in (1, 4, 16):
        prefix = integral = 0.0
        for j in range(n):
            r = (j + 0.5) / n
            p = 8/9 * (1 - (1-r)**9)
            step = (1 - (1-p)**T) / (r*n)
            integral += exp(-2*prefix - step) / n
            prefix += step
        print(n, T, integral + exp(-2*prefix))
~~~

**Failure tests.** The argument uses fixed bounded proposal density, finite $T$ and shrinking sublevels. A deterministic reflection may move within a small rank set with probability one. A covariance scaled to the shell can have density growing like $1/r_s$. Neither satisfies this forcing estimate. The [adaptive-scale question](adaptation.md) asks for a different rate in precisely that setting.
