# Physical proposals with a fitted ellipsoid

[Acceptance proofs](GateTargets.lean) · [Public examples](CheckExtensions.lean#L4056) · [Prior-reversible mixtures](mix-laws.md) · [Recheck](next-session.md#recheck-from-the-project-root)

A fitted $2\times2$ covariance can change which physical moves are possible. For an independent redraw on the unit square at a known positive ridge, the support of the attempted kernel across seeds determines all three covariance entries. For any fixed positive ridge and $N\ge3$, almost surely the first fit falls outside every menu in a prescribed countable list of finite menus. The menu and its nonnegative weights can depend on the cloud and deletion order. The weights must be common to the seeds. [The precise statement](../../ParticleGatePhysical.lean) compares attempted kernels up to prior-null sets of seeds.

The fitted sampler and its deterministic reference have the same marginal Gaussian limit for each bounded completed total or posterior contrast at their own fixed positive tolerance stops. The actual scaled biases and variances converge as well. These results also cover singular matrices, score atoms with carried ranks, and finite deadlines beyond the crossing by a fixed margin.

## Apply the result

Take a standard Borel probability $\pi$, a measurable bounded nonnegative score $L$, and $T=m>0$ Markov kernels $K_j$ reversible for $\pi$. When the score law is atomless, use [the prior theorem](../../ParticleGatePrior.lean) and two measurable physical coordinates $x,y\in L^2(\pi)$. In a proof with these hypotheses the calls are

```lean
import ParticleExtensions
open NestedSampling ParticleReview

-- hx and hy give measurability, bx and by' give MemLp at exponent 2.
obtain ⟨D, h⟩ := Gate.atomlessCLT π hL h0 hb hm K hK hrev
have comparison := h.compare_ball hx hy bx by' hτ
obtain ⟨t, stop⟩ := comparison.stopped hδ
obtain ⟨V, hV, both⟩ := stop.posterior hu bu
have fitted := both _ comparison.fitted
have reference := both _ comparison.reference
```

Here `hτ` and `hδ` give strictly positive constants. The report mark $u$ has proofs `hu : Measurable u` and `bu : ∃ U : ℝ, ∀ a, |u a| ≤ U`. Use `stop.total hu bu` for signed totals, with $u=L$ for evidence. [`GateTargets.ball_reports`](GateTargets.lean) checks the uncapped and deadline calls together.

For atoms or structural zeros assume $\pi\{L>0\}>0$ and use `Gate.scoreCLT π hL h0 hb ha hm K hK hrev`. The working prior is the full prior times an independent uniform. The rank of $(a,v)$ is
$$
z(a,v)=\pi\{L>L(a)\}+v\,\pi\{L=L(a)\}.
$$
Compose physical coordinates, score and reports with `Prod.fst`. Draw the fresh tie coordinate as part of the base proposal, even when the physical point is unchanged. If either the gate or the strict rank test fails, retain the old **pair**, including its old tie coordinate. Both tests must pass for the fresh coordinate to replace the old one. [`GateTargets.score`](GateTargets.lean) uses centres on the original prior. It does not assert an every-stream hit for a sampler copying only zero-score labels.

## What the matrix does

At event $k+1$ use the new deletion order to remove one maximum-rank label. All other labels survive, including ties. The native row under [`Menu.targetLaw`](../../ParticleMenuNative.lean) starts with $N=n+2$ independent labels. Fit on the $N-1$ survivors with equal weights, freeze the matrix, draw a uniform surviving parent and keep the matrix fixed through all $T$ attempts. At each attempt draw $b$ from $K_j(a,\cdot)$, apply a fresh independent uniform gate to the pair $(a,b)$ and require a destination rank strictly below the deleted rank. A rejection leaves the walk at $a$.

Write $C$ for the covariance obtained from the five survivor means of $x,y,x^2,y^2,xy$, with divisor $N-1$. The [shape](../../ParticleGateCovariance.lean) stores the two diagonal entries of $A=C/(\tau+\operatorname{tr}C)$ and the off-diagonal entry shifted by $1/2$. The clipping and denominator extension on arbitrary input vectors agree with this formula for every cloud and every population cut. For a displacement $d=(x(a)-x(b),y(a)-y(b))$ let
$$
F(d)=d^\top(I+A)d,\qquad
q(d)=\frac14+\frac{F(d)}{4(1+\|d\|^2)}.
$$
The [tapered gate](../../ParticleGateBall.lean) keeps the proposed pair with probability
$$
a(d)=(3/8-q(d))_+
=\frac{(1-\|d\|^2-2d^\top A d)_+}{8(1+\|d\|^2)}.
$$
In particular, $I\preceq I+A\preceq2I$ even for singular covariance. Positive gate probability means $d^\top(I+2A)d<1$. The radii in feature space lie between $1/\sqrt3$ and $1$, with shorter radii in higher-variance directions. The probability is at most $1/8$ and vanishes on the boundary. This construction thins a fixed reversible draw. It neither rescales that draw nor supplies a Gaussian random walk with covariance proportional to $C$. It makes no efficiency claim.

The [affine companion](../../ParticleGateMatrix.lean) uses $q$ itself, which lies in $[1/4,7/8)$ throughout the cube. The entries matter, but affine dependence on a cube admits interpolation among the eight vertex kernels. The positive part in the tapered gate changes that conclusion.

## Why the support identifies the covariance

On the [curved ridge](../../ParticleGatePhysical.lean), the base move redraws independently from the unit square. Use the two physical coordinates for both the fit and the displacement. `CurvedRidge.physical_ellipsoid hm` fixes the simulator before $\tau$ and covers all band half-widths $0<w<1/2$, including the nonconvex band at $1/128$.

1. [Axis and diagonal tests](../../ParticleGateDirections.lean) distinguish any two shapes by an open set of displacements. The [square argument](../../ParticleGatePlane.lean) locates an open set of seeds and a disjoint open target inside the square. Knowing positivity for every open target, with a separate null set of seeds allowed for each target, identifies the shape. For known $\tau>0$, `Gate.Valid.shape_injective` then recovers $C$.
2. A menu of $l$ fixed kernels with nonnegative weights has at most $2^l$ different positivity patterns, indexed by the active subset. Consequently at most $2^l$ shapes can agree with such mixtures for prior-almost every seed. Normalisation of the weights is unnecessary.
3. For $N\ge3$ a survivor coordinate variance is a nonconstant quadratic in one independent diffuse coordinate once the other labels and the removed label are fixed. [`Gate.shape_avoids`](../../ParticleGateDiffuse.lean) excludes any prescribed countable set of shapes simultaneously for all possible victims. [`first_attempt_not_mixture`](../../ParticleGatePhysical.lean) applies this on the native stream to any prescribed countable collection of finite menus. The cloud statement holds for every deletion order.

This is a statement about the first fitted **attempt**, before the strict test. It does not identify the completed birth kernel or assert separation at later events. An independent [interval result](../../ParticleGateInterval.lean) checks the two available parents themselves for $N=3$. With uniform prior, clipped identity score, a half-step walk and fitting coordinates $2a^2,0$, each finite Markov menu fails on a positive-probability set of clouds. No common weights reproduce even positivity of the two forward atoms. Both destinations pass the strict score and rank tests for every deletion order.

## Proof of the common law

The general construction takes a [`Gate.FilterFamily`](../../ParticleGateDefs.lean), a jointly measurable acceptance probability $a_p(x,y)$ symmetric in the endpoints, uniformly $B$-Lipschitz in $p\in[0,1]^r$ in the sup norm. Both gates above work with $B=1/2$ even for atomic base proposals on the moving boundary. For a continuous link $g$ of finitely many integrable means use `Menu.Lift.VectorInference.compare_integrable (h G) hf bf hg`. For a three-parameter gate use `h.compare_matrix G hx hy bx by' hτ`. This allows the displacement coordinates to differ from the fitting coordinates.

1. **Frozen law.** The attempted kernel is
   $$
   K_j^p(x,dy)=a_p(x,y)K_j(x,dy)+
   \left(1-\int a_p(x,b)K_j(x,db)\right)\delta_x(dy).
   $$
   [Symmetric accepted flux](../../ParticleGateBalance.lean) and diagonal rejection preserve reversibility. [The draw coupling](../../ParticleGateDraw.lean) uses one base draw and a fresh uniform. For each good seed the base exceptional set is independent of $p$, so agreement holds for all parameters on the same event. [The common simulator](../../ParticleGateLift.lean) is chosen before fitting.
2. **Uniform estimates.** For every common strict cut, seed and Borel $|f|\le1$, [one attempt](../../ParticleGateStep.lean) costs at most $2B\|p-q\|_\infty$ in absolute expectation difference. [Telescoping and rounding](../../ParticleGateFamily.lean) give a grid of size $(j+1)^r$ with error at most $2BT/(j+1)$. The [positive envelope](../../ParticleGateEnvelope.lean) composes $I+K_j$ in attempt order, with integral multiplier $2^T$. For tests in $[0,1]$ there is a [sharper product bound](../../ParticleGateProduct.lean) of $1-(1-e)^T$ whenever the two gate probabilities differ by at most $e\in[0,1]$ everywhere.
3. **Selection.** Put $r(s)=e^{-s}$. With features $f_i$ and link $g$, the time reference at event $k+1$ uses $p(k/N)$, where
   $$
   p(s)=g\left(\left(r(s)^{-1}\int_{z<r(s)}f_i\,d\pi\right)_i\right).
   $$
   [Survivor means](../../ParticleGateFeature.lean) give convergence in probability of the next vector after $\lfloor Ns\rfloor$ events for almost every positive $s$. [Tracking](../../ParticleGateTracking.lean) transfers this to the selected strict product and the common record law. These uniform bounds and the coupling justify using a cloud-dependent parameter.
4. **Reports.** Let $r_k=r(k/N)$ and $D_k(u)=\sum_{j=1}^k(r_{j-1}-r_j)u(X_j^{\rm dead})$. The [completed total](../../ParticleMenuTargetNumbers.lean) is $Y_k(u)=D_k(u)+r_k\bar u_k$ with the live mean after replacement. At the first $J\ge1$ with $r_J\bar L_J<\delta D_J(L)$ report $Y_J(u)$ or $Y_J(Lu)/Y_J(L)$. Equality continues the search. A miss gives index zero and a zero denominator gives posterior zero. A [finite search](../../ParticleMixDeadline.lean) uses the last completed index on a deadline miss.

For fixed $\delta>0$, $J/N$ converges in probability to the unique positive $t$ with
$$
(1+\delta)\int_{z<r(t)}L\,d\pi=\delta\pi L.
$$
A deadline at $\lfloor N b_n\rfloor$ may use any deterministic $b_n$ eventually bounded below by a constant strictly above $t$. For each report $Y$ and centre $c=\pi u$ or $c=\pi(Lu)/\pi L$, respectively, [`Mix.Report`](../../ParticleMixRare.lean) gives measurability and
$$
\sqrt N(Y-c)\Rightarrow\mathcal N(0,V),\qquad
\sqrt N(\mathbb EY-c)\to0,\qquad N\operatorname{Var}(Y)\to V.
$$
The same $V\ge0$ works for the fitted and reference rules and these deadlines. It may depend on the mark, report and filter. This is a marginal comparison. A joint coupling with negligible root-scale difference would be an additional result.

For the regularised fit, [`GateTargets.whole_walk`](GateTargets.lean) also tests the next vector, using the fresh order for event $J+1$. The strict product at that vector approaches the product at $p(t)$ in outer probability, simultaneously over every seed, measurable $[0,1]$ test and **common** cut. It does not compare two different random cuts.

## Singularities and changes of component count

- **Unregularised fit.** [`Gate.rawShape`](../../ParticleGateRaw.lean) divides by the trace when positive and returns the identity form at zero. Use `Menu.Lift.VectorInference.compare_raw_shape (h G) hx hy bx by'`. If the population trace vanishes at $s_0\ge0$, [`raw_shape_flat_rate`](../../ParticleGateSingular.lean) gives, for every fixed $s>s_0$ and natural $p$, probability $o(N^{-p})$ that any next shape after $k\ge\lfloor Ns\rfloor$ is nonidentity. The stopped reports include the first zero time. Next-vector consistency is proved at positive trace or strictly after a previous zero.
- **Support jump.** [`CurvedRidge.physical_raw_ball`](../../ParticleGateRidge.lean) fits the same band indicator twice and uses physical displacements on the square. The reference increment $A$ is the projection onto the diagonal before the $1/8$ band crossing and zero from the crossing onward. From $(7/8,3/4)$ to $(1/4,3/8)\times(1/8,3/16)$ the reference attempt probability changes from zero to at least $1/10240$. Both endpoints lie in the band. The statement concerns the reference before the rank test.
- **Two peaks.** [`TwinPeaks.physical_matrix hm`](../../ParticleGateExamples.lean) fits clipped position and score with a half-step base walk on the unit interval. [`GateTargets.peaks`](GateTargets.lean) checks $13/4,7/2,4,5,21/4$, using one tolerance per level across both gates and all positive ridges. The [strict cuts](../../ParticleTwinPeaksSaddle.lean) are connected, disconnected, disconnected, connected and connected, respectively. The split occurs at $7/2$ and the lower peak vanishes at $5$. From either core $(1/8,3/8)$ or $(5/8,7/8)$ the probability of proposing into the other component of the **fixed** score-four cut is zero for the tapered gate and in $[7/36,19/72]$ for the affine gate on every cloud. `matrix_bridge_stopped` compares the latter readout at the next fit with its reference uniformly over both cores and all attempt positions. Acceptance at the random cut, retention of a mode and the number of live labels there are separate questions.

The [hard ellipsoid](hard-laws.md) uses an indicator with a uniform bound on proposal-averaged disagreement. The shared simulation API takes a [`Gate.Screen`](../../ParticleHardScreen.lean). A `Gate.FilterFamily` converts automatically. The hard result includes truncated square priors and a [first-birth comparison](HardTargets.lean#L145) after the strict test at the selected parent.

The integrability assumptions above concern the fit. Reported marks and the score are bounded. Fitted error bars, stopping-time fluctuations and shrinking adaptive tolerances remain open for this family.
