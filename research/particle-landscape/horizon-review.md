# A short-interval test for growing horizons

[Proof review](proof-review.md) · [Existing necessary condition](boundaries.md#a-necessary-horizon-restriction) · [Raw comparison](../../ParticleHorizonEvents.lean)

**Proposed argument, 24 December 2026.** This is a proof on paper. The [current Lean theorem](../../ParticleLateHorizonSupport.lean) requires $Ne^{-H_N}\to\infty$. The argument below suggests the stronger necessary condition
$$
 \frac{e^{H_N}\log N}{\sqrt N}\longrightarrow0 .
$$
It concerns the original fixed Gaussian walk, the unstandardized root-$N$ path containing `.record (.unitCut d)`, and `RawComparison` with vanishing absolute error against the prescribed continuous Gaussian law. No sufficiency or claim about a scalar pivot follows.

## A deterministic upper bound on increases

Let $z$ denote prior rank, $r_t=e^{-t}$ and $\Lambda_t$ the interpolated [historical record](../../RefreshRecords.lean), normalized by $N$. For the indicated coordinate write
$$
 U_N(t)=\sqrt N\big(\Lambda_t(1_{\{z<r_t\}})-1\big).
$$
The fluid centre is exactly one. For $s\le t$, first shrink the cut on all old observations, then add the fractional and complete births between the two times. The first change is nonpositive. The second has total mass $t-s$ exactly, even inside one event cell. Thus
$$
 U_N(t)-U_N(s)\le\sqrt N(t-s)
$$
on every stream. Copies and tied ranks pose no exception.

Let $X$ be the corresponding coordinate of the comparison law. For **any finite list** of intervals $[s_i,t_i]\subseteq[0,H_N]$ of length $\Delta$,
$$
 \Pr\{\max_i (X(t_i)-X(s_i))>\sqrt N\Delta+2\varepsilon\}\le\varepsilon .
 \tag{1}
$$
Indeed the $\varepsilon$-neighbourhood of this event contains no raw path. Use the second clause of `RawComparison` just as in [`RawComparison.support`](../../ParticleLateHorizonSupport.lean). There is one event and one error allowance, even if the list grows with $N$.

## What the original covariance forces

Use [`refreshXiCov_gaussian_eq_xiCov`](../../RefreshBackwardGaussian.lean) and [the original covariance formula](../../Challenge.lean#L470). For a list of differences the covariance dominates the Gram matrix in $L^2(\pi)$ of
$$
 f_i=b_{t_i}-b_{s_i},\qquad b_t(x)=\mathrm{rareClock}(M,0,t,x).
$$
Each $b_t$ has prior mean one by [`rareClock_mean`](../../ParticleE2Variance.lean). The omitted term is positive semidefinite. Extend each backward test by zero after its own terminal time. The quadratic form of the omitted matrix integrates the fluid variance of a linear combination. This step uses the **two-time** formula. The asymptotic size of the marginal variance alone gives no increment bound.

For $t\ge1$ [`rareClock_comparison`](../../ParticleE2Variance.lean) gives
$$
 b_t(x)=1_{\{z(x)<e^{-t}\}}\exp\!\left(\int_0^t h(v,x)\,dv\right)+R_t(x),
 \qquad 0\le R_t(x)\le Ct ,
$$
where $h$ is the all-rejection probability. Since $0\le1-h(v,x)\le C e^{-v}$ [uniformly in the seed](../../ParticleE2Acceptance.lean), the exponential is between $e^{t-C}$ and $e^t$. On $e^{-t}\le z<e^{-s}$ the large term occurs only in $b_s$. For $0<t-s=\Delta\le1$ and $t$ large, $b_t-b_s\le-c e^t$ there. Its prior mass is $e^{-t}(e^\Delta-1)$ by uniform ranks. Hence
$$
 \operatorname{Var}(X(t)-X(s))\ge c_1\Delta e^t .
$$

**First Lean target.** Take $t=H_N$ and $\Delta=1/\sqrt N$. On any subsequence with $\sqrt N e^{-H_N}$ bounded, the variance is bounded below by a positive constant. The Gaussian chance of exceeding two is then bounded away from zero. Choose $\varepsilon$ smaller than that bound and $1/2$ in (1). This would prove $\sqrt N e^{-H_N}\to\infty$ and already exclude $H_N=(3/4)\log N$ despite $Ne^{-H_N}\to\infty$.

## Many disjoint intervals

To obtain the logarithm, suppose along a subsequence that $\sqrt N e^{-H_N}\le D\log N$ for fixed $D\ge1$. Set
$$
 B=\log(\sqrt N/(D\log N)),\qquad m=\lfloor N^{1/8}\rfloor,\qquad
 \Delta=\kappa/\sqrt N,\qquad 0<\kappa<1 .
$$
Take $m$ consecutive intervals ending at $B\le H_N$. All endpoints are $B+o(1)$. Write $A_i=[e^{-t_i},e^{-s_i})$ in rank and $A=\bigcup_i A_i$. These disjoint sets each have mass comparable to $\Delta e^{-B}$.

* On $A_i$, $|f_i|\ge c e^B$. Thus the disjoint parts $1_{A_i} f_i$ give an $L^2$ norm at least $c'\sqrt{\Delta e^B}\|\alpha\|_2$ in a combination with coefficients $\alpha_i$.
* On $A\setminus A_i$, $|f_i|\le C(B+\Delta e^B)$. Both main terms vanish or both are present, with exponents differing by at most $\Delta$. The two remainders cost $O(B)$. By Cauchy–Schwarz the norm of the combined error on $A$ is at most $C'm(B+\Delta e^B)\sqrt{\Delta e^{-B}}\|\alpha\|_2$. Its ratio to the preceding lower bound tends to zero.

Restricting the full norm to $A$ now gives a covariance lower bound of $\sigma^2 I$ in quadratic form order, where $\sigma^2=c_2\kappa/(D\log N)$ with $c_2>0$ independent of $D,\kappa$ for sufficiently large $N$. The vector of increments therefore has the law of iid normals with this variance plus an independent centered Gaussian residual. This follows by adding the covariances, allowing a singular residual.

Choose $\kappa$ so $2\kappa D/c_2<1/8$. For $x=2\kappa/\sigma$, integrating the standard normal density over $[x,x+1/x]$ bounds the tail below by a constant times $e^{-x^2/2}/x$ for $x\ge1$. Multiplication by $m$ sends this lower bound to infinity. Thus the largest iid term exceeds $2\kappa$ with probability tending to one. At its first maximizing index the residual is nonnegative with conditional probability at least $1/2$ by independence and symmetry. The chance that some increment exceeds $2\kappa$ is at least $1/2-o(1)$. This contradicts (1) for $\varepsilon<\min(\kappa/2,1/4)$.

## What to try for sufficiency

Start with the single unit cut under Gaussian increments and a short explicit window. Track the constants in the linearized record error, a finite-time-grid joint normal approximation and the two moduli of continuity. Choose the grid size after estimating those errors together. A first useful target would be a specified multiple of $\log\log N$ for raw events. Keep the [five absolute errors](../../ParticleHorizonPath.lean) separate. In particular, a bound for laws alone does not control high raw supremum moments on expanding intervals. The [available logarithmic LLN](../../ParticleHorizonRangeRecord.lean) and [unspecified growing comparison](../../ParticleHorizonRaw.lean) do not supply a quantitative Gaussian approximation.
