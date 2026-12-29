# Fitting the uncorrected stopping time

**All six statements are proved in Lean.** For $d\ge4b$, the same upper-tail rule covers every positive deterministic $\delta_N\to0$, including schedules that cross the population mesh infinitely often. The comparison with **actual** bias and variance assumes $N\delta_N$ eventually bounded away from zero. The model rank law is an input to the rule. [Public calls](CheckExtensions.lean#L3491) · [Original statements checked independently](TimeClosure.lean#L125) · [Verification](next-session.md#recheck-from-the-project-root)

## What the interval estimates

Use the original Gaussian walk under `Model`, including ties, the fresh deletion order and the first strict uncapped hit after replacement. Write $N=n+2$, $p=2b/d$, $Z$ for evidence, $v_k=e^{-k/N}$ and $K$ for the hit index at $\delta_N>0$. For positive tolerance [`stopExists_of_pos`](../../Challenge.lean#L275) gives a hit on every stream. The target is the **positive exact crossing** $t_N$ where `remainderCentre` equals $\delta_N$ times `deadCentre`. Put $r_N=e^{-t_N}$ and $T_N=N^p(t_N-K/N)$. The sign matters for the upper tail.

Import `ParticleExtensions` and open `ParticleReview.Shrinking`. Use `hδ` for positivity on every row, `hd` for convergence of $\delta_N$ to zero, `ht` for the positive crossing and `hdim` for $4b\le d$. For $d<4b$ the [existing Gaussian time result](../../ParticleLateStopCriterion.lean) covers every shrinking schedule.

| [Public theorem](../../ParticleTimeClosure.lean) | What it gives |
|---|---|
| `mesh_time_moving_all M hδ hd ht hdim ε he` | The outer probability that **some** real threshold has absolute upper-tail error at least $\varepsilon>0$ tends to zero. |
| `mesh_time_upper_all M hδ hd ht hdim` | `TimeClosure.upper` evaluated at $t_N$ converges in distribution to uniform on $[0,1]$. |
| `mesh_time_coverage_all M hδ hd ht hdim hα hle hβ` | For $0\le\alpha\le\beta\le1$, the probability of accepting $t_N$ tends to $\beta-\alpha$. |
| `mesh_time_interval_all M hδ hd ht hdim hα hle hβ` | For $0<\alpha\le\beta<1$, finite measurable endpoints describe the entire accepted interval on each row, with the same coverage limit. |
| `mesh_time_fit_above M hδ hd ht hdim ha hl ε he` | With $N\delta_N\ge a_0>0$ eventually, both components of [`aboveError`](../../ParticleTimeAboveFit.lean) tend to zero in probability. |

The [95% interval](../../ParticleTimeUniformInterval.lean) accepts a candidate $s$ when the fitted tail at $N^p(s-K/N)$ belongs to $[1/40,39/40]$. The fitted parameters stay fixed as $s$ varies. With $f(s)$ the tail and $[l,r]$ the accepted set, $\{l\le s\}=\{f(s)\le\beta\}$ and $\{r\ge s\}=\{f(s)\ge\alpha\}$ prove measurability. This retains both ends of flat parts of the distribution function. Boundary probabilities 0 and 1 allow unbounded intervals.

The [earlier compact results](../../ParticleTimeFitEndpoint.lean) remain available for `meshTimeUpper` when $N\delta_N$ eventually lies in a compact positive interval. The two rules agree at $d=4b$. The earlier rule sets the Gaussian coordinate to zero for $d>4b$. The new rule retains it at every finite population.

## Computing the statistic from the run and a model law

At the pilot tolerance $\max(\delta_N,N^{-1/2})$ record the [hit index and the minimum live likelihood](../../ParticleTimePilot.lean). Its index $K'$ satisfies $K'\le K$. With $\bar L_K$ the live mean after replacement, use [these inputs](../../ParticleTimeFitData.lean)

$$
\widehat u=Nv_K,\qquad
\widehat c=\frac{1-\min_i L_i(K')}{v_{K'}^p},\qquad
X=\frac{(1+\delta_N)v_K\bar L_K}{\delta_N},\qquad
\widehat W=\widehat V_{\rm G3}/X^2.
$$

Here $\widehat V_{\rm G3}$ is `g3EvidenceVariance` at $K$. Let $A_{p,u}$ have law [`meshRankLaw`](../../ParticleMeshRankLaw.lean), with mean $\mu(u)$ and variance $\sigma^2(u)$. The [fits](../../ParticleTimeFitMoments.lean) use

$$
\widehat b=\widehat c\left(\mu(\widehat u)-\frac{\widehat u^p}{1+p}\right),\qquad
\widehat s^2=\widehat c^2\sigma^2(\widehat u)+1_{\{d=4b\}}\widehat W.
$$

For [`TimeClosure.upper`](../../ParticleTimeClosureDefs.lean), evaluate the strict upper tail of
$$
\exp(z_2)\left(A_{p,\exp(z_1)}-\frac{\exp(z_1)^p}{1+p}\right)+z_3G_0,
\quad z=\left(\log\widehat u,\log\widehat c,N^{p-1/2}\sqrt{\widehat W}\right).
$$
The [product law](../../ParticleTimeFitShape.lean) integrates out an independent standard normal $G_0$. The run needs no extra draw. The mass is always positive. If the pilot is zero, `Real.log 0 = 0` makes the coefficient one in this law alone. The moment formulas still use the raw pilot. The pilot converges to $c=$ `meshPeakCoefficient`, which is positive. The rank law is model dependent. Its inputs are the power, mass and [Laplace exponent](../../ParticleMeshExponent.lean) $\psi$, which uses the full model holding probability `rareHolding M s x` at a minimizer $x$ for $s\ge0$. Computing that deterministic function may itself require model information beyond the run. The [finite cube characterization](endpoint-plan.md#deterministic-description-of-the-rank-law) supplies a mathematical specification. An executable evaluator with error bounds remains future work.

## Why the fit works

**Continuity and moments.** Use auxiliary rows at tolerance $u/(ZN)$ for the proof. For *every* $u_n\to u>0$ the [row results](../../ParticleTimeFitRows.lean) converge to the table at $u$. For a single bounded continuous test choose increasing rows approximating the table at each fixed $u_j$ within $1/j$. Fill the omitted masses by $u$. The same limit proves continuity. Compactness now gives uniform convergence by taking a convergent subsequence of any failing masses. The [diagonal lemma](../../ParticleTimeFitDiagonal.lean) works also for the triple of first moment, second moment and variance. [The table theorems](../../ParticleTimeFitTable.lean) allow every $p>0$ for each weak test and $0<p\le1$ for moments.

**No atoms.** Fix $u>0$, $0<p\le1$. At the deterministic `meshIndex u n` let $Y(a)$ be $N$ times the completed strict total for rank below $a/N$. Write $w=1/(j+1)$, $J=(j+1)^2$, $x_i=((i+1)w)^{1/p}$. On the **same stream** compare the [translated sums](../../ParticleMeshShiftGrid.lean)
$$
S_\ell=w\sum_{i=0}^{J-1}\left(1-\min\left(1,\frac{Y(\ell+x_i)-Y(\ell)}u\right)\right).
$$

1. For every fixed $\ell\ge0$ the [iterated marginal limit](../../ParticleMeshShiftCube.lean) is $A_{p,u}$. Send $N$ to infinity at fixed $j$, then $j$ to infinity. The increment transforms depend on interval lengths. Products of exponential coordinates determine the cube law by monomial moments.
2. Fix $m\ge1$ and a failure budget $\varepsilon>0$. Choose $R\ge1$ large to ensure $Y(R)\ge2u$ with eventual failure probability at most $\varepsilon/2$ by the Laplace test at 1. For any $\gamma>0$ choose $0<h\le1$ small so $Y(mh)\le\gamma h$ with the same guarantee. Indeed the [test](../../ParticleMeshShiftTail.lean) $1-\exp(-Y(mh)/h)$ has limiting expectation $1-\exp(-mh\psi(1/h))$, tending to zero by [sublinearity](../../ParticleTimeMomentExponent.lean).
3. Choose $0<d_0\le1$ from the [bounded derivative](../../ParticleMeshShiftPower.lean) so $(y+d_0 h)^{1/p}\le y^{1/p}+h$ on $[0,R]$. Use $\gamma=ud_0/(8R)$ in step 2. Take $w\le d_0h/2$ and $Jw\ge R$. For two shifts from $0,h,\ldots,(m-1)h$ with $\ell+h\le r$, the first $q=\lfloor d_0h/w\rfloor$ terms of $S_\ell$ give at least $qw/2$. Compare term $i$ of $S_r$ with term $i+q$ of $S_\ell$ on the grid extended by zero beyond the cap. The shift costs at most $\gamma h/u$ per unit width. Terms with $i\ge\lfloor R/w\rfloor$ vanish. Thus [the gap](../../ParticleMeshShiftGap.lean) is at least $qw/2-R\gamma h/u\ge d_0h/8$.
4. Centre a continuous tent of height one and radius one third of this gap at any proposed atom. On the good event at most one of the $m$ tents evaluated at these sums is positive. The expected sum is at most $1+m\varepsilon$. Passing to the iterated limits bounds the atom by $1/m+\varepsilon$. This proves [`meshRankLaw_atomless`](../../ParticleMeshRankAtomless.lean) without any independence between shifts.

**Compact coverage for [`meshTimeUpper`](../../ParticleTimeFitPivot.lean).** At $N\delta_N\to\rho>0$, the fitted parameters converge to $(\log(\rho Z),\log c,1_{\{d=4b\}}\sqrt{V}/Z)$ with $V=$ `lateVariance`. [The limiting law](../../ParticleTimeFitIdentity.lean) is exactly the law of the weak limit of $T_N$. [Actual moments](../../ParticleTimeFitActual.lean) follow from the time moment theorem and positive limiting variance. [Standardization](../../ParticleTimeFitStandard.lean) retains the model-dependent shape. A positive affine scale preserves atomlessness, and averaging translations against the independent Gaussian preserves it even at zero Gaussian scale. This makes the [strict tail jointly continuous](../../ParticleTimeFitTest.lean) in parameters and threshold. Slutsky and the probability integral transform now give the uniform pivot. [Compact extraction](../../ParticleTimeFitCompact.lean) uses uniqueness of the exact crossing on the selected rows. It transfers the common pivot and error limits even when the raw time law varies along subsequences.

## Review of the six proofs

The [library declarations](../../ParticleTimeClosureDefs.lean) state the targets separately from the proofs. The [public check](TimeClosure.lean) keeps the original definitions in a separate namespace and applies the library proofs directly. A changed hypothesis, sign, normalization or event would fail this check unless Lean could identify the two definitions.

| Original statement | Proof | Key point |
|---|---|---|
| `SmallRank` | [`small_rank`](../../ParticleTimeSmallRank.lean) | Test the rank average itself, in every dimension. |
| `LargeRank` | [`large_rank`](../../ParticleTimeLargeRank.lean) | Remove the independent Gaussian once from the time law. The first two moments also converge. |
| `MovingLaw` | [`moving_law`](../../ParticleTimeAllRates.lean) | One exceptional set controls all strict tails on the line. |
| `AllRates` | [`all_rates`](../../ParticleTimeAllRates.lean) | Evaluate at the observation on the same stream. The limiting tail is continuous. |
| `AboveMoments` | [`above_moments`](../../ParticleTimeAboveFit.lean) | Take the ratio after both variances have a common positive limit on the finer scale. |
| `CubeTails` | [`cube_tails`](../../ParticleTimeUniformCube.lean) | The same finite cube works at neighbouring masses and all thresholds. |

The original sampler and event convention enter through G2T.3–7 and the fixed-prefix totals through G5.53–61. The [source comparison](proof-review.md#use-the-original-non-adaptive-proof-as-the-benchmark) explains why the late-index arguments need their own estimates. Here the previously proved [positive mesh law](endpoint-plan.md), [finer joint law](occupancy-review.md#the-finer-law-below-the-mesh) and [above-mesh time law](../../ParticleTimeBandEndpoint.lean) supply those estimates.

## Matching the two ends of the table

Let $x$ minimize the potential, $c=$ `meshPeakCoefficient M x`, $C=$ `rareCoefficient M x`, $V=$ `lateVariance M`, $a=1/2-p$ and $\kappa_p=2p^2/((1+p)(1+2p))$. Write $G\sim\mathcal N(0,V)$, independent of the rank term. The [weight](../../ParticleTimePilotRows.lean), [pilot](../../ParticleTimePilotLimit.lean) and [evidence fit](../../ParticleTimeFitData.lean) give $\widehat u/(N\delta_N)\to Z$, $\widehat c\to c$ and $\widehat W\to V/Z^2$ in probability on every shrinking schedule.

### Small mass

Set $R(u)=1+\max(0,\log(1/u))$. For $u\downarrow0$,
$$
R(u)^p A_{p,u}\Rightarrow E^p,\qquad E\sim\operatorname{Exp}(\text{rate }Tg_\Sigma(0)/p_\pi(x)).
$$
The [row identity](../../ParticleTimeSmallRows.lean) at tolerance $u/(ZN)$ multiplies each survivor's powered rank by $R(u/Z)^p$. Every tied label enters. The [ratio lemma](../../ParticleTimeSmallScale.lean) gives $R(u/Z)/R(u)\to1$. Projecting the joint submesh law to the rank coordinate therefore keeps the term even when evidence noise dominates time.

Given $u_j\to0$ and one bounded continuous test, choose increasing rows approximating its scaled table integral at $u_j$ to within $1/(j+1)$ using [`time_rank_weak`](../../ParticleTimeFitRows.lean). Keep the original vanishing mass sequence on unselected rows. The entire sequence satisfies the submesh theorem. Restriction to the chosen rows gives the table limit without a uniform approximation assumption at zero. This argument gives weak convergence only.

### Large mass

For $d\ge4b$ and $u\to\infty$,
$$
u^a\left(A_{p,u}-\frac{u^p}{1+p}\right)\Rightarrow\mathcal N(0,C\kappa_p)
$$
with convergence of the mean, second moment and variance. The [diagonal proof](../../ParticleTimeLargeDiagonal.lean) compares one frequency, the mean and variance together. With $u$ fixed, scale the time test by $u^a$ **before** passing to the mesh limit. If table values repeatedly miss a closed neighbourhood of the desired limit, choose on row $n$ the largest bad index $k\le n$ for which the row also misses the neighbourhood and $u_k/(ZN_n)<1/N_k$. Each fixed bad index qualifies eventually. The chosen indices thus diverge, the tolerance shrinks and the mesh ratio diverges.

The [scale comparison](../../ParticleTimeBandRescale.lean) uses $r_N/\delta_N\to Z$. Multiplying the above-mesh statistic by $(\delta_N Z/r_N)^a\to1$ gives precisely $(N\delta_N Z)^a T_N$. This contradicts the bad rows for the projected law. The [projection](../../ParticleTimeLargeProjection.lean) is $c$ times the centred scaled rank variable plus independent noise of variance $W=1_{\{p=1/2\}}V/Z^2$. At equality $u^a=1$ and $\kappa_{1/2}=1/6$. At frequency $\xi/c$ [divide](../../ParticleTimeLargeGaussian.lean) by the positive Gaussian characteristic factor, subtract $W$ from the variance and undo the positive coefficient $c$. Lévy's theorem gives the rank law. The variance identity recovers the second moment.

## From moving laws to a single pivot

Take $u_N=N\delta_N Z$, $R_N=R(N\delta_N)$ and $J_N=\sqrt N/(NR_N)^p$. The [matching condition](../../ParticleTimeMatch.lean) uses the same deterministic multiplier on $T_N$ and on the law with **any deterministic** relatively consistent mass, consistent log pilot and consistent evidence standard deviation. These multipliers are proof devices. The run never chooses a regime.

| Regime | Multiplier | Common limit |
|---|---|---|
| [Positive finite mass](../../ParticleTimeUniformFinite.lean), $u_N\to u>0$ | $1$ | $c(A_{p,u}-u^p/(1+p))+1_{\{p=1/2\}}G/Z$ |
| [Diverging mass](../../ParticleTimeHighMatch.lean) | $u_N^a$ | Centred Gaussian of variance $c^2 C\kappa_p+W$ |
| [Vanishing mass](../../ParticleTimeSmallMatch.lean), $J_N\to j<\infty$ | $\sqrt N/N^p$ | $jcE^p+G/Z$ |
| [Vanishing mass](../../ParticleTimeSmallWeights.lean), $J_N\to\infty$ | $R_N^p$ | $cE^p$ |

At large mass, $u_N^a N^{-a}=(Z\delta_N)^a$. Each fitted rank law is centred at **its own** mass. Replacing $\widehat u^p$ by $u_N^p$ in this centring can amplify a relative error by $\sqrt{u_N}$. At small mass, $R(\widehat u)/R_N\to1$ and $R(\widehat u)^p\widehat u^p\to0$. The [product argument](../../ParticleTimeGaussianLift.lean) includes zero Gaussian scale. The [small-mass limits](../../ParticleTimeFineIdentify.lean) have no atoms even at the two extremes.

**Uniformity and evaluation.** [`uniform_tail`](../../ParticleTimeUniformTail.lean) uses finitely many continuity windows on a bounded interval and the two exterior tails. A [product neighbourhood argument](../../ParticleTimeMatchTransfer.lean) upgrades deterministic input convergence to one bound for the random fit on `probabilityRows`. Any failure would give a sequence of increasingly accurate inputs on strictly increasing rows, extendible by the limiting inputs elsewhere. The sampling and fitted tails are then close to the same limit uniformly in the threshold. Undo the positive scale to obtain the simultaneous bound. Evaluate the continuous limit tail at the scaled observation and use the probability integral transform and a vanishing row perturbation. There is no conditioning on the fitted values. The finite sampling distribution can have atoms.

**Oscillation.** [`all_schedules`](../../ParticleTimeRegimeCombine.lean) applies to the failure probability and to each bounded continuous test of the pivot, both of which depend only on $(n,\delta_n,t_n)$. A failing subsequence has a further subsequence in one of the four cases. Keep its row numbers and fill omitted tolerances by $N^{-1/2}$, $\rho/N$ or $N^{-2}$ as appropriate. Below the mesh [explicit fillers](../../ParticleTimeRegimeFill.lean) realize each permitted limit of $J_N$. At $d=4b$ only zero is possible. Uniqueness of the positive crossing preserves the given times on the selected rows. Each case contradicts failure.

**Moment boundary.** The [actual](../../ParticleTimeAboveActual.lean) and [fitted](../../ParticleTimeAboveTable.lean) biases on the scale $u_N^a T_N$ vanish for diverging ratios. Both variances on this scale tend to $c^2C\kappa_p+W>0$. The comparison uses the original moment fit, with the critical indicator. It gives
$$
\max(1,N\delta_N)^a |\widehat b-\mathbb E T_N|\longrightarrow0,\qquad
\frac{\widehat s^2/N^{2p}}{\operatorname{Var}(K/N)}\longrightarrow1
$$
in probability when $N\delta_N\ge a_0>0$ eventually. The scale ratio in the bias comparison tends to $Z^{-a}$ along diverging ratios. Masking rows below $a_0$ allows the same schedule argument. The [ridge example](time-ridge.md) rules out unrestricted moment transfer below the mesh.

## Approximating the model law

Let $M.V(x)=0$, $0<p\le1$, $u>0$, $w=1/(j+1)$, $J=(j+1)^2$ and $S_u(y)=\Pr(A_{p,u}>y)$. Take $B_j=$ `meshCubeGrid` at this power, width, size and mass under any cube law satisfying `MeshGridMoments`. Such laws [exist](../../ParticleMeshIdentification.lean). For each $\lambda>0$ and every real threshold, [`TimeClosure.cube_bracket`](../../ParticleTimeBracket.lean) gives
$$
\Pr(B_j>y)\ \le\ S_u(y)\ \le\ \Pr(B_j\ge y-w)+\tau_j,\qquad
\tau_j=\exp\{\lambda u-(j+1)^{1/p}\psi(\lambda)\}.
$$
The strict lower bound needs neither a shift nor an error allowance. Equality on the upper side matters because the finite cube sum may have atoms.

1. At $k=$ `meshIndex u n`, [`rowGrid`](../../ParticleTimeBracketDefs.lean) uses the actual denominator $Nv_k$. On each stream extend the grid with the same width until it covers all powered ranks. Dropping nonnegative terms from this right sum gives the [unconditional lower bound](../../ParticleTimeBracketLower.lean) against the empirical moment.
2. If the moment exceeds the grid by more than $w$, the completed strict total at the final rank $(j+1)^{1/p}$ must be less than $Nv_k$ by `meshTotal_bridge`. The [exponential Markov bound](../../ParticleTimeBracketTail.lean), $Nv_k\to u$ and the Laplace limit bound the limiting upper probability of this event by $\tau_j$.
3. With $j$ fixed pass to the [cube limit](../../ParticleTimeBracketLaw.lean) and the weak rank limit. [Portmanteau](../../ParticleTimeBracketTransfer.lean) uses an open ray for the lower probability, a closed ray for the upper one and continuity of the rank tail at $y$. Only marginal convergence is needed.

For $p=2b/d$, $d\ge4b$, the [cube sums](../../ParticleTimeUniformCube.lean) increase with mass on the same cube. This sandwiches moving masses between fixed neighbours. Continuity of the rank law and compactness give `cube_tails` uniformly on compact positive masses and the entire real line. [`rank_tail_mono`](../../ParticleTimeBracketLower.lean) passes the order to the rank tail. The [fitted law](../../ParticleTimeCubeFit.lean) inherits the same error bound after centring, positive scaling and convolution with the same independent Gaussian. [`cube_fit_tails`](../../ParticleTimeCubeFit.lean) is uniform also in the log coefficient and Gaussian coefficient, including a zero Gaussian coefficient.

For every fixed $\lambda>0$, [`cube_bracket_close`](../../ParticleTimeBracketClose.lean) proves that the gap $\Pr(y-w\le B_j\le y)+\tau_j$ tends to zero uniformly over those masses and thresholds. Bound the closed upper probability by the open cube tail at $y-2w$, then use the lower bound there. The [uniform shift estimate](../../ParticleTimeBracketWidth.lean), `cube_tails` and the largest mass in the compact range control the three errors. This yields convergence without a prescribed refinement rate.

## First assignments

This deferred numerical project is separate from the [proved adaptive joint CLT](adaptive-joint.md). Its goal is to compute certified enclosures for the two finite probabilities. Start with one mass and threshold and a model that supplies verified enclosures for $\psi$. The following steps are proposed.

1. **Astra, continuous bounds.** Minorize the lower indicator by a linear ramp from zero to one on $[y,y+\eta]$. Majorize the upper indicator by the ramp on $[y-w-\eta,y-w]$. Prove the composed tests have Lipschitz constant at most $w e^u/(u\eta)$ in the sum of absolute coordinate distances, including at zero coordinates.
2. **Astra, polynomial error.** Bound the uniform error of the tensor Bernstein approximation of degree $m\ge1$ per coordinate by $Jw e^u/(2u\eta\sqrt m)$ using the binomial variance. Show the widened bracket closes as $j$ increases, $\eta$ decreases to zero and this bound vanishes.
3. **Fable, finite integration.** Express each polynomial integral through the [prescribed moments](../../ParticleMeshIdentification.lean). Propagate enclosures of the Laplace exponent and all arithmetic, including cancellation in signed sums. Report the cost before choosing a grid. Direct expansion has $(m+1)^J$ coefficients.
4. **Integration and independent review.** Use monotonicity to pass from pointwise enclosures to neighbouring masses and thresholds. Treat the Gaussian convolution separately. Keep proof modules separate and send compiled results to fresh Opus readers. Check the final numerical error independently of the asymptotic coverage theorem.

## Acceptance checks

The [six original definitions](TimeClosure.lean#L42) have direct public proofs. The [examples](CheckExtensions.lean#L3491) cover alternating small, fixed and large ratios on the original rows, both dimension cases, three small-mass weights at $p=1/3$, a zero pilot, and boundary and interior probability thresholds. The [finite cube calls](CheckExtensions.lean#L3584) cover the explicit bracket, monotonicity, closing width and fitted tails.

The [project checks](next-session.md#recheck-from-the-project-root) include the Lean build, public imports and compiled axiom audit. The [deterministic checks](check_review.py) include 1,400 finite bracket comparisons with rational arithmetic, 352 translated grid comparisons, 256 submesh identities and 1,815 endpoint comparisons with a flat interval. They test finite algebra. A certified executable evaluator and finite-sample coverage bounds remain open.
