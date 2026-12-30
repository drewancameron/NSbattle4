# Physical mixtures fitted from the survivors

[Public checks](MixTargets.lean) · [Eight examples](CheckExtensions.lean#L3972) · [Finite menus](menu-laws.md) · [Recheck](next-session.md#recheck-from-the-project-root)

The fitted sampler and a deterministic reference have the same marginal Gaussian limit for a bounded completed total or posterior contrast at their own first strict stops. Their actual scaled biases tend to zero and their scaled variances have the same limit. The new parameter is a probability in the whole interval $[0,1]$. It can depend on the survivor covariance even when the covariance is singular.

**Unbounded observables.** If $Lu$ remains bounded, the [weighted ratio theorem](intrinsic-laws.md#the-unbounded-position-estimate) gives the original weak law. The guide separates moment conditions for clipping, logarithmic deadlines and arbitrary strict searches. [The reciprocal-score example](../../ParticleIntrinsicUnbounded.lean) proves the required inverse moment directly from the first $N$ births.

## Use the theorem

Let $\pi$ be a standard Borel probability, $L$ a measurable bounded nonnegative score, and $K_{b,j}$ prior-reversible Markov kernels for two schedules $b$ and $T>0$ attempts $j$. With atomless score law, [the prior theorem](../../ParticleMixPrior.lean) fixes one lift before the number of features, their values, the fitting function and the tolerance are chosen. For measurable $\pi$-integrable features $f_j$ and a continuous map $g$ from their finite vector of means to `Mix.Weight`, use the following proof steps.

```lean
import ParticleExtensions
open NestedSampling ParticleReview

-- In a proof with the above hypotheses
obtain ⟨D, h⟩ := Mix.atomlessCLT π hL h0 hb hm K hK hrev
have comparison := h.compare_integrable hf bf hg
obtain ⟨t, stop⟩ := comparison.stopped hδ
obtain ⟨V, hV, both⟩ := stop.posterior hu bu
have fitted := both _ comparison.fitted
have reference := both _ comparison.reference
```

Here `hm : 0 < m` certifies that $T=m$ is positive. The hypotheses `hf` and `bf` give measurability and integrability coordinate by coordinate. The remaining hypotheses are `hg : Continuous g`, `hδ : 0 < δ`, `hu : Measurable u` and `bu : ∃ B : ℝ, ∀ y, |u y| ≤ B`. Use `h.compare` for bounded features or `stop.total hu bu` for a signed total. In `fitted` and `reference`, `.1` gives measurability and `.2` gives the weak, bias and variance limits. The [acceptance proofs](MixTargets.lean) spell out the types and the order of quantifiers.

With score atoms, use `Mix.scoreCLT π hL h0 hb ha hm K hK hrev` with `ha : 0 < (π {y | 0 < L y}).toReal`. The working prior is $\pi$ times an independent uniform. The working score is $L(x)$ on the pair $(x,v)$ and the rank is
$$
z(x,v)=\pi\{L>L(x)\}+v\,\pi\{L=L(x)\}.
$$
Every attempted physical proposal gets a fresh independent tie coordinate, including a proposal equal to the current physical point. Rejection retains the old pair. [The draw law](../../ParticleMixAugment.lean) is pointwise in the current state. To fit in physical coordinates use $f_j\circ\mathrm{Prod.fst}$. Use `stop.evidence_original hL hb` and `stop.posterior_original hL hu bu` for [centres on the original prior](../../ParticleMenuReports.lean). Here `bu` bounds the original mark $u$. This treats structural zeros on the full prior with carried ranks. An algorithm using raw tied scores would need its own analysis.

## Event and report

Write $\pi,z,L$ for the working prior, rank and score. For an atomless score, $z(x)=\pi\{L>L(x)\}$. The [native row](../../ParticleMenuNative.lean) has $N=n+2$ independent initial labels and independent event blocks under `Menu.targetLaw`. At event $k+1$ a fresh order removes one maximum-rank label. All other labels survive, including ties. [The fit](../../ParticleMixStatistic.lean) applies $g$ to the means over these $N-1$ labels. The reference uses $i(k/N)$, where
$$
r(s)=e^{-s},\qquad
i(s)=g\left(\left(\frac{1}{r(s)}\int_{z<r(s)} f_j\,d\pi\right)_j\right).
$$
Freeze the weight $p$ before drawing the uniform surviving parent. Attempt $j$ uses $pK_{\mathrm{true},j}+(1-p)K_{\mathrm{false},j}$ with a fresh coin at each attempt. The candidate must have rank strictly below the deleted rank.

For $r_k=r(k/N)$ the [completed total](../../ParticleMenuTargetNumbers.lean) is
$$
Y_k(u)=D_k(u)+r_k\overline u_k,\qquad
D_k(u)=\sum_{j=1}^k(r_{j-1}-r_j)u(X_j^{\rm dead}).
$$
Here $\overline u_k$ counts every live label after replacement. The first $k\ge1$ with $r_k\overline L_k<\delta D_k(L)$ gives the index $J$. Equality continues the run. A miss gives index zero, so the total is the initial mean. The posterior $Y_J(Lu)/Y_J(L)$ is zero at a zero denominator.

For every predictable selector and fixed $\delta>0$, $J/N$ converges in probability to the unique positive $t$ with
$$
(1+\delta)\int_{z<r(t)}L\,d\pi=\delta\int L\,d\pi.
$$
Fix a bounded measurable mark $u$. For the total let $c=\pi u$, and for the posterior let $c=\pi(Lu)/\pi L$. For each report $Y$, one $V\ge0$ works for all selectors tracking the same reference. Both the fitted and reference rules satisfy
$$
\sqrt N(Y-c)\Rightarrow\mathcal N(0,V),\qquad
\sqrt N(\mathbb E Y-c)\longrightarrow0,\qquad
N\operatorname{Var}(Y)\longrightarrow V.
$$
These are marginal statements for the two runs. They do not assert that their difference vanishes on the root scale under common randomness.

[Finite searches](../../ParticleMixDeadline.lean) preserve all three limits with **the same** $V$. For any deterministic $H_n$ eventually at least some $b>t$, search through $\lfloor NH_n\rfloor$ inclusive and report there on failure. The miss probability is $o(N^{-p})$ for every natural $p$. [The transfer](../../ParticleMixRare.lean) for bounded reports needs only $N$ times the probability of disagreement to vanish. Use `stop.total_deadline hL h0 hb' hδ hu bu` or `stop.posterior_deadline hL h0 hb' hδ hu bu` with `hb' : ∀ y, |L y| ≤ B`.

For arbitrary measurable indices $J$ with $J/N\to t\ge0$ in probability, [the common-law projections](../../ParticleMenuTargetLaw.lean) give weak limits. Each theorem chooses its own variance before the selector and index. `MixTargets.consistent_time` checks the total for a continuous reference via `D.mix_common hi`. For a measurable reference with a tracking clock, use `D.mix_common_of_reference comparison.measurable comparison.reference`. `posterior_limit_of_common` also requires $\pi L>0$. The index may inspect the entire row. Actual moment limits need a separate argument in this generality.

## How the continuum enters the proof

1. [Telescoping](../../ParticleMixProduct.lean) bounds the difference of the two strict $T$-attempt operators on every measurable unit-bounded test by $2T|p-q|$, uniformly in starting point and cut. The [lower grid](../../ParticleMixFamily.lean) with $j+1$ cells covers both endpoints. The error $2T/(j+1)$ meets the walk family's square-root bound.
2. [The positive envelope](../../ParticleMixEnvelope.lean) uses the ordered product of $I+K_{\mathrm{true},j}+K_{\mathrm{false},j}$. Each factor multiplies the prior integral by three. The resulting constant $3^T$ is independent of the cut and weight. `Mix.dominatedEnvelope` gives $(1+\rho)^T$ when a fixed prior-reversible schedule dominates all choices pointwise up to the factor $\rho$ at each attempt.
3. [The draw](../../ParticleMixDraw.lean) splits the original noise measurably into a coin and an independent full attempt. [The lift](../../ParticleMixLift.lean) and [shared seeds](../../ParticleMixShared.lean) use both branch simulations on one conull set. The [coupling of the target and lifted rows](../../ParticleMenuCoupling.lean) conditions on the current cloud. There are only finitely many order choices to handle. No intersection of uncountably many probability-one events is needed.
4. [Tracking](../../ParticleMixTracking.lean) means that for almost every positive time $s$ the weight for event $\lfloor Ns\rfloor+1$ converges in probability to $i(s)$. The operator bound gives the [common record law](../../ParticleMenuTracking.lean) without a rate. [Uniform convergence of survivor means](../../ParticleMixRandomTime.lean) also gives `D.fit_weight_random` and `D.fit_weight_stopped` for continuous $g$ and integrable features. `D.nextWeight C n ζ k` uses the order for event $k+1$ after $k$ replacements. This distinction matters when $k=J$.
5. [A Borel fit](../../ParticleMixFallback.lean) can use `h.compare_ae` when $g$ is continuous at the population feature vector for almost every time. The zero-trace case below needs an extra argument because discontinuity can persist for an entire interval.

**A separate coupling between weights.** For a fixed interval with endpoints $p,q$, the probability that any branch changes across it is [exactly](../../ParticleMixCoin.lean) $1-(1-|p-q|)^T\le T|p-q|$. This bounds the outer probability of any birth disagreement under a shared event block, simultaneously for every common cloud, victim and pair of weights in the interval. The Gaussian limit uses the operator estimate in step 1 and the row coupling in step 3.

## Covariance and loss of variation

For measurable $x,y$ in $L^2(\pi)$, [use the five features](../../ParticleMixL2.lean) $x,y,x^2,y^2,xy$. Write $a,b$ for the survivor variances and $c$ for their covariance, all with divisor $N-1$. The [regularised fit](../../ParticleMixCovariance.lean) is
$$
p=\tfrac12+\frac{c}{\tau+a+b},\qquad \tau>0.
$$
Replacing $a+b$ by $\max(a+b,2|c|)$ defines a continuous function on all feature vectors with values strictly between zero and one. It agrees with the formula on actual survivor and strict-cut moments. Use `h.compare_covariance_L2 hx hy bx by' hτ` and `D.covariance_weight_stopped_L2`. No determinant lower bound is required.

[The unregularised result](../../ParticleMixSingular.lean) `h.compare_raw_L2 hx hy bx by'` uses $\tau=0$, clipping to $[0,1]$ and returning $1/2$ at zero trace. Its `BorelComparison` supplies the same `fitted`, `reference` and `stopped` fields as `MixComparison`, with continuity of the reference required only at almost every positive time. At positive trace the link is continuous. If the population trace vanishes at $t\ge0$, [both features are constant almost everywhere](../../ParticleMixFlat.lean) on that cut and every later cut. [Clearance](../../ParticleMixClear.lean) and preservation of this property then give, for each fixed $s>t$ and every natural $p$,
$$
N^p\Pr\{\exists k\ge\lfloor Ns\rfloor:\ \text{next weight after }k\ne 1/2\}\longrightarrow0.
$$
Only the first zero time can escape the tracking argument. The stopped report law holds even at that time. Convergence of the next fitted weight at the discontinuity is a separate question.

## Examples and scope

- [Two peaks](../../ParticleMixPeaks.lean) use interval steps of lengths $1/2$ and $1/16$. On the unit interval the probability of the longer step is eight times the survivor variance, capped at one. The reference attains every weight from $1/24$ to $2/3$. At the score-four cut its weight is $41/72$. [The stopped kernel](../../ParticleMixRandomTime.lean) at the next fitted weight gives limiting one-attempt proposal probability $41/144$ of reaching the opposite component of the **fixed** score-four cut, uniformly over the two cores and attempt positions. Acceptance at the random cut and survival of a mode are separate questions. `MixTargets.two_peaks` checks scores $13/4,7/2,4,5,21/4$ across both changes in component count.
- [The curved ridge](../../ParticleMixExamples.lean) mixes two axis redraws using the survivor fraction in the band of half-width $1/8$. The reference reaches one. The checked band of half-width $1/128$ is nonconvex. With the same band indicator in both covariance slots, [the unregularised reference](../../ParticleMixRidge.lean) jumps from one to one half. `MixTargets.zero_trace` places the crossing exactly at the jump.
- [The atomic example](MixTargets.lean) uses four equiprobable states of scores $0,1,2,2$, with coordinate redraws. The evidence centre is $5/4$ and the posterior mean of the score is centred at $9/5$.

The fit changes a scalar probability between two fixed reversible schedules. [The fitted ellipsoid](gate-laws.md) uses the full two-coordinate covariance to change the support of a physical proposal. Integrability here concerns fitting features. The reported marks and likelihood remain bounded, and the tolerance remains fixed.
