# The excess clock variance of finite-step Metropolis nested sampling

14 December 2026

**Update, 21 December.** [E2](research/particle-landscape/efficiency.md#e2-the-exact-rare-threshold-coefficient-for-fixed-gaussian-moves) sharpens the rare-threshold bound below. [Lean](ParticleE2.lean) identifies the coefficient of inverse mass for fixed Gaussian proposals, including the initial variance. The row limits cover the post-replacement clock and the capped strict threshold reports. The strict excess over the ideal clock at each positive fixed level remains a separate analytical result.

**Scale-dependent proposals.** For covariance $\sigma^2 e^{-2s/d}I$, [Lean proves](ParticleScaleAttempts.lean) that the deterministic backward variance grows linearly in $b$ for every sufficiently large fixed attempt count. [The Gaussian square identity](ParticleScaleConvolution.lean) and [accepted quadratic form](ParticleScaleAccepted.lean) verify the positivity argument of section 3 for these isotropic increments. The [fitted and oracle row laws](ParticleAdaptive.lean) identify births conditional on the cloud and order. A fixed-level population theorem for these rows remains open. [Results and numerical checks](research/particle-landscape/adaptation.md)

**Every fixed, finite Gaussian random-walk replacement strictly increases the limiting log-mass clock variance above the ideal value.** Fix an observation time $b>0$, a positive-definite proposal covariance $S$, and $T\ge1$ Metropolis attempts per birth. Let $q_N(b)$ be the largest prior mass among the live particles after $\lfloor Nb\rfloor$ deletions. Write $\Gamma_b$ for the Gaussian limit of $\sqrt N[-\log q_N(b)-b]$. Under the assumptions of the project's joint CLT its variance satisfies

$$
\boxed{\displaystyle
\operatorname{Var}(\Gamma_b)
= b+2\int_0^b
\operatorname{Cov}\big(w_s^b(X_s),w_s^b(Y_s)\big)\,ds
> b.}
$$

Here $X_s$ has the deterministic constrained prior at event time $s$, and $Y_s$ is obtained by running the actual $T$-attempt replacement from $X_s$ at that cut. The function $w_s^b$ is the backward response of the clock at $b$ to a birth at $s$. The formula measures which differences between potential parents a child retains and how much those differences matter for the terminal clock. For the project's numerical setting $T=4$, each covariance is exactly the **variance across parents of their two-attempt expected response**. Both cutoff conventions have this limit. [Clock projections and covariance](model/Challenge.lean#L470) · [Joint path and moment theorem](Solution.lean)

There is also a consequence for rare events. With the Gaussian proposal scale fixed, the relative variance coefficient grows on the order of $1/a$ as the target mass $a$ vanishes, compared with $\log(1/a)$ for ideal splitting. The order takes the population limit first. [Rare-threshold argument](#rare-thresholds-with-fixed-proposal-scale)

## Relation to last-particle splitting

The comparison uses the same observable on both sides. At a fixed likelihood threshold of prior mass $a=e^{-b}$, let $J_N$ be the number of deletions until the current live population clears the threshold. Under independent constrained draws $J_N$ is Poisson with mean $Nb$. In the finite-step RW sampler, monotonicity and the continuous path limit justify inversion at the fixed level. This gives a Gaussian limit for $\sqrt N(J_N/N-b)$ with variance $\operatorname{Var}(\Gamma_b)$. Thus $a^2[\operatorname{Var}(\Gamma_b)-b]$ is the excess **limiting Gaussian variance** of the survival-probability estimate $(1-1/N)^{J_N}$. At a deterministic observation time the project's moment theorem also gives convergence of the actual scaled clock variance. Evidence and posterior means have different backward responses. [Fixed-threshold inversion](PARTICLE_SYSTEMS_LITERATURE_REVIEW.md#two-consequences-for-particle-system-theory) · [Guyader, Hengartner & Matzner-Løber, Theorem 1](https://perso.lpsm.paris/~aguyader/files/papers/ghm.pdf)

Cérou & Guyader obtained an ideal contribution plus nonnegative mutation terms for static splitting with a fixed surviving fraction. Cérou, Delyon, Guyader & Rousset obtained an ideal contribution plus variation in the probability of reaching the target from a branching position for last-particle splitting of trajectories. In the identity above, the corresponding quantity is the covariance of the same clock response before and after mutation of a *static* position. Its sign depends on a property of the Metropolis operator. [Static AMS, eq. (3.2)](https://arxiv.org/pdf/1408.6366) · [Dynamical AMS, eq. (2.12)](https://doi.org/10.1137/18M1187477) · [Positivity of Metropolis operators, §3.4](https://doi.org/10.1214/ECP.v18-2507)

## Proof

### 1. The terminal clock response has zero trace at the moving boundary

The model has a positive normalized $C^2$ prior density $p$ with finite second moment in dimension $d\ge2$. The likelihood is $L=\exp[-(V/2)^\beta]$, with $\beta>0$ and $V$ a $C^3$ uniformly strongly convex potential of minimum zero. The sets $A_s$ below are strict sublevels of this likelihood potential. [Formal model](model/Challenge.lean#L62)

Use $s=k/N$ for event time, $r_s=e^{-s}$, $A_s=\{x:z(x)<r_s\}$ and $C_s=\mathbf1_{A_s}$. Since $z$ is uniform under the prior $\pi$, the limiting live law is $\mu_s=e^s C_s\pi$, with $\mu_0=\pi$. Write $K_s$ for one constrained Metropolis attempt and $P_s=K_s^T$. The deterministic kernel preserves $\mu_s$. Set $w_s^b=U_{s,b}C_b$ for $0\le s\le b$, where $U$ is the backward operator in the joint CLT. Its clock covariance at $b,c$ is

$$
\operatorname{Cov}_{\pi}(w_0^b,w_0^c)
+\int_0^{b\wedge c}\operatorname{Cov}_{\mu_s}(w_s^b,w_s^c)\,ds.
\tag{1}
$$

The physical representative matters. The terminal test vanishes on and outside $A_b$. In every positive-order term of the backward series the outermost generator carries a strict cut at a time later than $s$, where the live set is smaller than $A_s$. Consequently $w_s^b(x)=0$ at every $x$ with $z(x)\ge r_s$. This includes the shell itself, where the trace is taken. The trace term drops out of the first-time backward integral equation, giving the pointwise formula

$$
w_s^b(x)=C_b(x)+\int_s^b C_v(x)P_v w_v^b(x)\,dv .
\tag{2}
$$

The positive ordered series gives $0\le w_s^b\le e^{b-s}$ uniformly in $T$. For each fixed $x$, (2) is absolutely continuous in its lower time endpoint, with derivative $-C_s(x)P_s w_s^b(x)$ almost everywhere. All integrands are jointly measurable and bounded on a fixed horizon. The values assigned to the generator at $s=0$ have no effect on the integral. [Unit-rate strict cut](model/Challenge.lean#L370) · [Terminal support and physical trace](EvidencePositiveEvolution.lean#L92) · [First-time backward equation](EvidencePositiveEquation.lean#L193) · NSbattle3 G5.57–59

### 2. Differentiate the response moments under a fixed prior

The support identity makes $\mu_s w_s^b=e^s\pi(w_s^b)$. Differentiating this last expression using (2) gives $ (\mu_s w_s^b)'=\mu_s w_s^b-\mu_s P_s w_s^b=0$. Its terminal value is one. For $b\le c$, put $h_s^j=w_s^j-1$ on the live set for $j=b,c$, and write

$$
D_s=\operatorname{Cov}_{\mu_s}(w_s^b,w_s^c)
= e^s\pi(w_s^b w_s^c)-1,\qquad 0\le s\le b .
$$

Using the product rule in this expression and reversibility of $P_s$ gives

$$
\begin{aligned}
D_s'
 &=D_s+1-\mu_s\big[(P_s w_s^b)w_s^c+w_s^b(P_s w_s^c)\big]\\
 &= D_s-1-2\langle h_s^b,P_s h_s^c\rangle_{\mu_s}.
\end{aligned}
$$

These differentiation steps can equivalently be performed by integrating the pointwise absolutely continuous identities over time first, then applying Fubini under $\pi$. This avoids differentiating a discontinuous indicator on its moving shell. At the earlier terminal time $D_b=0$, since $w_b^b=C_b=1$ under $\mu_b$. Integrating and substituting into (1) gives the two-time identity

$$
\boxed{\displaystyle
\operatorname{Cov}(\Gamma_b,\Gamma_c)=b\wedge c+
2\int_0^{b\wedge c}\langle h_s^b,P_s h_s^c\rangle_{\mu_s}\,ds.}
\tag{3}
$$

For $b=c$, the inner product is exactly the covariance of an equilibrium parent and its child in the opening formula. These are pairs under $\mu_s(dx)P_s(x,dy)$. The finite population has its own dependent, empirical distribution of survivors. Formula (1) is what connects the calculation to that physical population. [Detailed balance and invariance](KernelInvariance.lean) · [Physical conditional birth law](MetropolisBirth.lean)

### 3. Why the Gaussian Metropolis covariance is positive

At an interior time $s>0$, put $A=A_s$. Strong convexity of the potential makes $A$ bounded. With $q_S$ the Gaussian increment density, the accepted part of $\langle h,K_s h\rangle_{\mu_s}$ is

$$
\frac1{r_s}\int_{A\times A} q_S(y-x)\min\{p(x),p(y)\}h(x)h(y)\,dx\,dy.
$$

For $u>0$ set $h_u=h\,\mathbf1_{A\cap\{p>u\}}$, extended by zero. Write the minimum of the two densities as the integral of their common superlevel indicators. The accepted part becomes $r_s^{-1}\int_0^\infty\|q_{S/2}*h_u\|_{L^2(dx)}^2\,du$, since two independent Gaussian increments of covariance $S/2$ sum to one of covariance $S$. The manipulations are absolutely integrable for the bounded responses here. The quadratic-form inequality extends to $L^2(\mu_s)$ by density and the Markov contraction property. Gaussian Metropolis positivity in this argument is a special case of the positive-proposal result of Rudolf & Ullrich. [Metropolis positivity, §3.4](https://doi.org/10.1214/ECP.v18-2507)

The holding term supplies a strict bound. For any $x\in A$, a Gaussian increment longer than $\operatorname{diam}(A)$ necessarily leaves $A$ and is rejected. Its probability $d_s>0$ is uniform over $x$ at this fixed $s$. Thus $K_s\ge d_s I$ as self-adjoint quadratic forms. The spectral theorem yields $P_s\ge d_s^T I$. For even $T=2m$ one also has the interpretation $\langle h_s^b,P_s h_s^b\rangle_{\mu_s}=\operatorname{Var}_{\mu_s}(K_s^m w_s^b)$. It is the covariance between the responses of two conditionally independent $m$-attempt offspring of the same equilibrium parent.

To obtain **strictness** one must also check that the centered response is nonzero. For every $0<s<b$, consider an interior point with $s<\lambda=-\log z(x)\le b$. The terminal test at $x$ vanishes, and the integrand of (2) vanishes once $v\ge\lambda$. Hence $0\le w_s^b(x)\le e^b(\lambda-s)$. A thin collar just inside $A_s$ therefore has $w_s^b<1/2$. This collar has positive $\mu_s$-mass because $z$ is uniform under $\pi$. Yet $\mu_s w_s^b=1$. It follows that the integrand in (3) on the diagonal is strictly positive for every $0<s<b$. At $b=0$ the clock limit is zero.

## Consequences and checks

**Joint clock observations.** For any finite list of times $b_i$ and real coefficients $u_i$, set $H_s=\sum_{i:s<b_i}u_i h_s^{b_i}$. Subtracting the Brownian covariance from (3) gives excess variance $2\int\langle H_s,P_s H_s\rangle_{\mu_s}\,ds$. It is strictly positive for every nonzero contrast of distinct positive times. To see this, restrict to the interval leading up to the largest time with nonzero coefficient, after all preceding such times. Only the final term survives there. Thus the excess is positive definite as a covariance matrix. Off-diagonal entries describe cross-time covariances and can be investigated separately. On every finite list of times the Gaussian vector therefore has the law of Brownian evaluations plus an independent Gaussian vector with the excess covariance. The identity leaves open the correlation structure of the excess increments.

**Sharp ideal benchmark.** For an independent refresh $P_s f=\mu_s f$, the centered term in (3) is zero. For the physical sampler the benchmark is also approached in an iterated limit. Take the population limit first and then increase $T$, holding $S$ and the observation times fixed. At any fixed $s>0$, the one-step kernel on $A_s$ dominates $\epsilon_s\mu_s(dy)$ as a measure, with

$$
\epsilon_s=\frac{r_s\,\inf_{x,y\in A_s} q_S(y-x)}
{\sup_{x\in A_s}p(x)}>0 .
$$

Indeed, the accepted density is at least $(\inf q_S)\,p(y)/(\sup p)$ on $A_s$. Splitting off this constant refresh leaves a Markov kernel preserving $\mu_s$, so the norm of $K_s^T$ on centered functions is at most $(1-\epsilon_s)^T$. The responses themselves vary with $T$, but (2) bounds them uniformly. Dominated convergence in (3) yields the Brownian covariance at any fixed finite list of times. This argument concerns sequential limits. Monotonicity in $T$ or a joint theorem for $T=T_N$ would require further work.

**Two algebraic checks.** On the diagonal let $v_s=D_s$. Since $0\le\langle h_s^b,P_s h_s^b\rangle\le v_s$, the differential inequality in reverse time gives $v_s\le e^{b-s}-1$. In particular $b<\operatorname{Var}(\Gamma_b)\le 2(e^b-1)-b$ for $b>0$. As a separate check, take the earlier project's fresh-or-copy kernel $P_s=\alpha(s)I+(1-\alpha(s))\Pi_s$, where $\Pi_s f=\mu_s f$ is independent refresh. Then $v'_s=(1-2\alpha(s))v_s-1$, $v_b=0$. Solving this scalar equation and exchanging the two time integrals gives excess $\int_0^b m(s)\,ds$, with $m(0)=0$ and $m'=2\alpha+(2\alpha-1)m$. This recovers the earlier pair-count variance formula, including the coefficient two (NSbattle3, `FOUNDATIONS_SCOPE.md`, section 2).

### Rare thresholds with fixed proposal scale

The limits in $T$ and in rarity describe different behavior. Keep $S,T$ and the model fixed. Take $N\to\infty$ at each fixed $b$, then let $b\to\infty$. The clock variance satisfies

$$
\operatorname{Var}(\Gamma_b)=\Theta(e^b).
\tag{4}
$$

To see why, fix $s_0>0$. The closure of $A_{s_0}$ is compact, and the prior density has a positive minimum $p_*$ there. Thus $\operatorname{Leb}(A_s)\le e^{-s}/p_*$ for $s\ge s_0$. The one-attempt acceptance probability is at most $c_0 e^{-s}$ uniformly over the live set, with $c_0=\|q_S\|_\infty/p_*$. The operator $I-K_s$ is nonnegative because $K_s$ is a self-adjoint contraction. It equals multiplication by the acceptance probability minus the accepted integral operator. Step 3 showed that the accepted operator is itself nonnegative. Hence $\|I-K_s\|_{2\to2}\le c_0 e^{-s}$ and, by a telescoping sum, $\|I-P_s\|_{2\to2}\le T c_0 e^{-s}$. The constants depend on the model, $s_0$, $S$ and $T$, independently of the terminal time.

Put $B=2Tc_0$. The diagonal equation from Step 2 now gives $v'_s\le -1-(1-Be^{-s})v_s$. Integrating backwards from $v_b=0$ yields, for $s_0\le s\le b$,

$$
v_s\ \ge\ \int_s^b\exp\!\left(\int_s^u(1-Be^{-\xi})\,d\xi\right)du
\ \ge\ e^{-Be^{-s}}(e^{b-s}-1).
$$

For $b>s_0+1$, the integral of $v_s$ over the fixed interval $[s_0,s_0+1]$ alone is at least a positive constant times $e^b$ for all sufficiently large $b$. Equation (1) gives the lower bound in (4), and the preceding scalar upper bound gives the other direction.

In terms of survival mass $a\downarrow0$, the relative variance coefficient of the fixed-threshold probability CLT is therefore of order $1/a$. Ideal last-particle splitting gives $\log(1/a)$. Direct independent Monte Carlo has relative variance coefficient $(1-a)/a$, so at equal population $N$ the two coefficients have the same *order in rarity*. The comparison counts particles. Work per run also includes the replacement attempts at each deletion. This is an iterated-limit statement about the clock and the fixed-level probability estimate. A shrinking proposal, a tolerance depending on population or an evidence estimate at such a tolerance poses a different asymptotic problem.

## Gaussian check

The two-dimensional G0 fixture uses a standard Gaussian prior, $V(x)=\|x\|^2$ and $S=I/8$. It gives the exact mass coordinate $z(x)=1-\exp(-\|x\|^2/2)$. The experiment records the current maximum mass after replacement. Each table entry is the sample variance of $\sqrt N(-\log q_N(b)-b)$ minus $b$, with one Monte Carlo standard error in parentheses. Each replacement setting uses 5,000 independent trajectories at $N=512$. The horizons within a setting share trajectories.

| Replacement | Excess at $b=1$ | Excess at $b=2$ |
|---|---:|---:|
| 1 attempt | 0.825 (0.037) | 2.734 (0.095) |
| 4 attempts | 0.279 (0.026) | 0.564 (0.051) |
| 16 attempts | 0.004 (0.020) | 0.041 (0.041) |
| Independent constrained refresh | −0.019 (0.020) | −0.032 (0.040) |

The four-attempt excess at $b=1$ was also 0.281 (0.025) at $N=128$. The 16-attempt signal at this horizon is smaller than its Monte Carlo error. Under ideal refresh the current maximum after $k$ deletions reveals the next ideal Poisson arrival, so its exact finite-row excess at an integer $Nb$ is $1/N$. The table estimates finite-population variances. Its error bars measure uncertainty across trajectories, and its range of horizons does not test the limit in (4). [All 15 estimates and seeds](numerical/clock_excess_results.csv) · [Independent physical sampler and variance calculation](numerical/clock_excess_study.cpp)

To replay the four-attempt and ideal rows on the recorded platform, run

~~~sh
c++ -O3 -std=c++17 numerical/clock_excess_study.cpp -o /tmp/clock_excess
/tmp/clock_excess 512 4 5000 815124
/tmp/clock_excess 512 ideal 5000 815120
~~~

The CSV supplies the arguments for the other three groups. Standard-library random distributions can vary across platforms.

A separate deterministic calculation evaluates the two sides of the identity for $b=1,T=4$. In G0 the angular integral of the Gaussian proposal is explicit, leaving a one-dimensional quadrature in prior mass. The grid includes the terminal cut as an edge. Integrating (2) backwards gives the same response for use in the original initial-plus-birth variance (1) and in the parent–child excess integral (3). Doubling the mass grid from 1,024 to 2,048 cells moved the first excess estimate from 0.28258 to 0.28296 and the second from 0.28353 to 0.28344. Both resolve an excess of about **0.283**, consistent with the four-attempt Monte Carlo rows. The differences across grids indicate the numerical precision of this calculation. Run the calculation with `python3 numerical/clock_excess_quadrature.py`. [Radial quadrature](numerical/clock_excess_quadrature.py)

## Verification and independent review

The new clock identity (3), its strict sign, and the late-horizon order (4) are analytical deductions. The project's **machine-checked** results supply the joint clock CLT, the physical representative at the moving shell, (2), the uniform response bound and reversibility of the full replacement. A direct Lean check specialized the support, trace and first-time equation to the terminal clock indicator. The default Lake build passed 4,372 jobs, and all 15 existing Python tests passed. The environment and source audits checked 5,841 compiled declarations and 2,450 source declarations, respectively. Both found only the three standard axioms. [CLT](Solution.lean) · [Cut and response](EvidencePositiveEvolution.lean) · [First-time equation](EvidencePositiveEquation.lean) · [Full replacement reversibility](KernelInvariance.lean#L238)

Independent Fable 5.2 proof and counterexample inquiries and fresh Claude Code reviews used the supplied CLT as a premise. Fable 5.2 and Opus 5.5 checked the sign of the covariance equation, the unit-rate strict cut, Gaussian positivity and the distinction between fixed-time finite-dimensional conclusions and uniform limits. The comparison was also checked in the solvable independent-refresh and pure-copy cases. A separate Fable 5.2 review checked the backwards differential inequality and constants for (4). The proof uses pointwise time integration under the fixed prior and states the rare-event comparison at equal population in the specified order of limits.
