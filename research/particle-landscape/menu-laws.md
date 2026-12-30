# Adaptive moves on the target space

**29 December 2026** · [Acceptance checks](MenuTargets.lean) · [Seven public examples](CheckExtensions.lean#L3887) · [Research programme](extension-review.md) · [Earlier bounded marks](prior-laws.md)

## What is proved

A sampler may use its surviving points to choose an entire sequence of prior-reversible proposals at each death. Both the statistic and the proposals act on the target state. Under the conditions below, a fitted sampler and its deterministic comparator have the **same limiting variance** for evidence and for any bounded posterior contrast. Each stops at its own first strict hit. Their scaled biases vanish and their actual scaled variances converge. A variance of zero is allowed.

The [two-scale walk](../../ParticleMenuExamples.lean) can jump between separated components. The [coordinate redraws](../../ParticleMenuProduct.lean) on a square have singular one-step distributions. Neither application uses a mixing-time estimate or a positive lower bound on the acceptance probability.

| Question | Lean entry point |
|---|---|
| Which adaptive rules share the same record path law? | [`AdaptiveRule.Follows.common`](../../ParticleMenuTracking.lean) |
| Which assumptions verify this on a target prior? | [`Menu.atomlessCLT` and `Menu.scoreCLT`](../../ParticleMenuPrior.lean) |
| How do the fitted and deterministic decisions compare? | [`Menu.Lift.Inference.all_switches`](../../ParticleMenuCompare.lean) |
| What happens at an arbitrary consistent time? | [`D.total_limit` and `D.posterior_limit`](../../ParticleMenuTargetLaw.lean) |
| What happens at the first strict hit? | [`D.stopped` and `D.Stopped`](../../ParticleMenuStop.lean) |
| How do we force termination? | [`D.deadlineIndex` and its limit laws](../../ParticleMenuDeadline.lean) |
| How do we recover original-scale reports with atoms? | [`evidence_original` and `posterior_original`](../../ParticleMenuReports.lean) |

## Sampler and assumptions

Take a standard Borel probability space $(E,\pi)$ and a bounded measurable $L\geq0$ with $\pi(L>0)>0$. The prior needs no reference density, compactness or positive moments of the coordinates. For a continuous score distribution put $z(x)=\pi(L>L(x))$. With atoms use the [randomized rank](../../ParticleRandomRank.lean)

$$
z(x,u)=\pi(L>L(x))+u\,\pi(L=L(x)),\qquad u\sim U(0,1).
$$

This includes score atoms at zero and at the maximum. Each attempted destination carries a fresh uniform. Raw score ties are ordered by this coordinate before the fresh deletion order resolves any remaining rank ties. A rejection keeps the current pair. The auxiliary coordinate travels with the state, including copies. Later formulas use $\pi$ for the working prior, including the uniform when present. Original observables ignore that coordinate. The theorem does not apply directly to an implementation that discards every point tied in the raw score.

Fix a finite nonempty menu, a positive number $m$ of attempts per birth and a prior-reversible Markov kernel for each menu entry and attempt. The ordered product need not be reversible. For population $N=n+2$ the [native recursion](../../ParticleMenuNative.lean) starts from iid target points and independent event noise.

1. At event $k+1$, use the live cloud after $k$ replacements and a fresh order. Delete one worst rank, breaking ties by that order. Every other label survives.
2. A measurable selector `C.c n k X o` can use that cloud and order, including the identity of the victim. It selects one entire schedule before seeing the parent or proposal draws.
3. Choose a survivor uniformly. Run the selected attempts, accepting destinations strictly inside the deleted rank cut. A boundary seed may remain at the boundary on rejection. Insert the result at the deleted label.

The physical simulation uses a [common presentation](../../ParticleMenuNative.lean) of the menu. `D.draw_law` identifies every attempted kernel at every state. The smooth plane still supplies a mathematical representation and the event noise. A [simultaneously stable set](../../ParticleMenuCoupling.lean) protects the rank and all attempt couplings along the infinite trajectory. [`D.trajectory_identDistrib`](../../ParticleMenuNumbersTransfer.lean) proves equality in distribution of the labelled clouds, births and deletions. This is an existence result for the representation. Computing ranks, drawing from supplied kernels and implementing a particular random number generator remain separate tasks.

## Two levels of the theorem

**Native finite menu.** Let $i(s)$ be a measurable deterministic menu choice. [`D.Chooses C i`](../../ParticleMenuTargetChoice.lean) requires that at almost every $s>0$ the probability of a different choice at event $\lfloor Ns\rfloor+1$ tends to zero. This probability is under the actual target law. No rate is required. [`GridStable i`](../../ParticleMenuChoice.lean) means $i(\lfloor Ns\rfloor/N)=i(s)$ eventually for almost every such $s$. This verifies that the deterministic clock is itself a witness. Measurability alone would allow a choice taking a different value at all rational grid times.

For a bounded measurable feature $f$, the [fitted decision](../../ParticleMenuSwitch.lean) compares the empirical variance on the $N-1$ survivors with a threshold $b$. The divisor is $N-1$. Write $r(s)=e^{-s}$ and let $\pi_s$ be the prior on $z<r(s)$ normalized by $r(s)$. The [limiting spread](../../ParticleMenuNativeSpread.lean) is

$$
v_f(s)=\pi_s(f^2)-\pi_s(f)^2,\qquad i(s)=\mathbf 1\{v_f(s)>b\}.
$$

The [survivor law of large numbers](../../ParticleMenuFeature.lean) holds under arbitrary menu selection. Continuity of $v_f$ and a null set of equality times give both comparison hypotheses. The set of thresholds with a positive measure of equality times is [at most countable](../../ParticleMenuThreshold.lean). The resulting exceptional set works simultaneously for every fixed tolerance and every mark. This includes jumps in the decision. A tie persisting over a time interval needs a separate argument.

**General adaptive rules.** [`A.Follows O`](../../ParticleMenuTracking.lean) works on a smooth witness model. The [oracle](../../ParticleMenuGenerator.lean) has jointly measurable draws in time, state and noise. On each finite horizon the adaptive rule must select from a reversible [walk family](../../ParticleAdaptiveWords.lean) with polynomial covering numbers and a [common positive envelope](../../ParticleAdaptiveRecords.lean). The envelope bounds the selected products on nonnegative tests and controls both suprema and prior integrals. The [tracking condition](../../ParticleMenuLocal.lean) asks for convergence in probability at almost every time, uniformly over starting points, strict cuts and bounded measurable unit tests in the product comparison. Families and constants may depend on the horizon and rule.

For a finite menu the [exact nets and summed envelope](../../ParticleMenuFamily.lean) supply these estimates automatically. Its envelope constant is the menu size times $2^m$. Infinite families need their own estimates, as in the [continuous mixture proof](mix-laws.md). This distinction matters for the [adaptive selection counterexample](adaptive-selection-example.md).

At a good time the [local estimate](../../ParticleMenuCell.lean) controls the centered record fluctuation uniformly over nearby walks and masses. A fourth-moment bound controls the exceptional event. Taking the population limit before shrinking the neighborhood avoids a rate assumption for the fitted choice. The integrated drift comparison and the [backward equation](../../ParticleMenuBackward.lean) give the finite-dimensional limits. For response $B_{s,t}f$ the [covariance](../../ParticleMenuBackwardRegularity.lean) is

$$
\operatorname{Cov}_{\pi}(B_{0,t}f,B_{0,v}g)+
\int_0^{t\wedge v}\operatorname{Cov}_{\pi_s}(B_{s,t}f,B_{s,v}g)\,ds
$$

in the witness coordinates. [`Follows.psd`](../../ParticleMenuTracking.lean) verifies positive semidefiniteness from a tracking witness. This part uses the family selection and envelope alone. [Tightness and uniqueness](../../ParticleMenuCutLaw.lean) give a common polygonal path law for any finite list of full and moving record tests. [`menuTotalLaw`](../../ParticleMenuLaw.lean) projects the full mark, the moving marked cut and the moving unit cut. The live error enters through a time integral. No continuity of the mark's shell mean is imposed. A fixed-time fluctuation theorem for arbitrary live marks would be a different statement.

## Reports and the stopping rule

At replacement $k$ the [total](../../ParticleMenuTargetNumbers.lean) for a bounded signed mark $g$ is

$$
Y_k(g)=\sum_{j=1}^k (r((j-1)/N)-r(j/N))g(D_j)+r(k/N)\,\bar g_k.
$$

Here $D_j$ is the deleted point and $\bar g_k$ is the live mean after replacement. The first strict hit is the least $k\geq1$ for which the remaining likelihood term is strictly less than $\delta$ times the dead sum. For fixed $\delta>0$ the [unique positive fluid crossing](../../ParticleMenuCrossing.lean) solves

$$
(1+\delta)\int_{z<r(t)} L\,d\pi=\delta\int L\,d\pi.
$$

[Consistency and vanishing miss probability](../../ParticleMenuIndex.lean) hold for every predictable menu selector. A miss gives index zero and thus the initial live mean. That convention defines a random variable on infinite streams. For a finite implementation, search only through $\lfloor NH\rfloor$ and report there on a miss. For every fixed $H>t$, [`deadline_miss_rate`](../../ParticleMenuDeadline.lean) gives $N^p$ times the probability of no hit by the deadline tending to zero for **every** natural $p$. The deadline and uncapped reports have the same limiting Gaussian laws.

Let $Y_N$ be the uncapped stopped total of $g$ with center $c=\pi(g)$, or the stopped posterior ratio for a bounded mark $u$ with center $c=\pi(Lu)/\pi(L)$. [`Stopped.total` and `Stopped.posterior`](../../ParticleMenuStop.lean) give a single $V\geq0$ for that report and every selector tracking the given clock, including `clock E i` under the grid hypothesis.

$$
\sqrt N(Y_N-c)\Rightarrow\mathcal N(0,V),\qquad
\sqrt N(\mathbb E Y_N-c)\longrightarrow0,\qquad
N\operatorname{Var}Y_N\longrightarrow V .
$$

Take $g=L$ for evidence. For the posterior put $\widehat Z=Y_k(L)$, $\widehat A=Y_k(Lu)$, $Z=\pi(L)$ and $A=\pi(Lu)$. Define $\widehat P=0$ if $\widehat Z=0$. Nonnegative weights imply $\widehat P\widehat Z=\widehat A$ even then, and $|\widehat P|\leq\|u\|_\infty$. The [pathwise error bound](../../ParticleMenuRatioBound.lean)

$$
Z|\widehat P-A/Z|
\leq |\widehat A-A|+\|u\|_\infty|\widehat Z-Z|
$$

puts only the positive deterministic evidence in the denominator. [Uniform moment bounds](../../ParticleMenuRatioMoments.lean) for the scaled error follow at every positive integer order. The fourth moment suffices for convergence of the first two moments. [Equality of laws on each row](../../ParticleMenuStoppedRatio.lean) transfers these claims to the target process.

## Two tests of the geometry

**Two peaks on the unit interval.** [`TwinPeaks.physical_walk`](../../ParticleMenuExamples.lean) chooses symmetric steps of length $1/2$ or $1/16$. The proposal returns the seed if the step leaves the unit interval, before applying the strict rank test. The feature equals the physical coordinate on the support. One threshold $b\in(1/192,41/576)$ works for all the following stops. Its existence is proved without specifying a numerical value.

| Score cut | Prior mass above | Result |
|---|---:|---|
| $13/4$ | $31/32$ | Connected cut |
| $7/2$ | $15/16$ | Split at the saddle |
| $4$ | $3/4$ | Two separated components. Variance $41/576$ selects the long step in the limit |
| $5$ | $1/4$ | Lower component gone. Variance $1/192$ selects the short step in the limit |
| $21/4$ | $3/16$ | One peak remains |

At score four the [single-attempt bridge probability](../../ParticleMenuBridge.lean) from either peak core is $1/2$ for the long step and zero for the short step. The short step is already selected in the limit on a nonempty interval just before the lower component disappears. The proof does not locate every switch or imply finite-population mode survival. [`native_crossing`](../../ParticleMenuPeaksCrossing.lean) gives a fixed positive tolerance for every score level strictly between three and six.

**Parabolic band on the unit square.** [`CurvedRidge.physical_axes`](../../ParticleMenuExamples.lean) redraws a single coordinate, keeping the other fixed. The feature is the indicator of $|y-x^2|<1/8$. Write $p$ for its prior mass. On the fluid path the feature has mean $q(s)=\min(1,p e^s)$ and variance $q(s)(1-q(s))$. The [explicit threshold](../../ParticleMenuBand.lean) $15/256$ gives one switch at $\log((15/16)/p)$, strictly before the entire cut is inside the reference band. The [axis definition](../../ParticleMenuProduct.lean) redraws the first coordinate before that time and the second thereafter. Positivity of the switch time follows from [`switchTime_mem`](../../ParticleMenuBand.lean). Every half-width $0<w<1/2$ has a positive tolerance realizing its fluid crossing. [The public test](MenuTargets.lean) takes $w=1/128$ and verifies nonconvexity on the square.

## Using the result

Import `ParticleExtensions` and open `NestedSampling ParticleReview`. For the ridge example let `hm` prove the attempt count is positive, `hδ` prove the tolerance is positive and `hu, bu` certify a bounded measurable observable on the square.

```lean
obtain ⟨D, h, decision, bands⟩ := CurvedRidge.physical_axes hm
obtain ⟨t, stop⟩ := h.stopped hδ
obtain ⟨V, hV, both⟩ := stop.posterior hu bu
have fitted := both _ h.fitted
have oracle := both _ h.reference
```

The projections `fitted.2.1`, `fitted.2.2.1` and `fitted.2.2.2` give weak convergence, scaled bias and scaled variance. [`posterior_pair`](MenuTargets.lean) checks the common variance quantifier. For a general prior use `Menu.scoreCLT` with arbitrary atoms or `Menu.atomlessCLT` for a continuous score distribution, followed by `h.all_switches` for Boolean menus or `h hi hg hδ` for an already verified clock.

## Remaining work

The [continuous mixture theorem](mix-laws.md) now extends the fixed finite menu to a fitted probability between two schedules. This includes a covariance-based weight with a zero-trace fallback. Allowing the fitted matrix to change the proposal kernel itself still requires uniform operator and simulation estimates. A continuous family of deterministic step lengths can be discontinuous in the required operator norm.

The theorem allows heavy-tailed priors with bounded features and bounded marks. Unbounded evidence, adaptive error bars, a fluctuation law for the adaptive stopping index and shrinking adaptive tolerances remain separate targets. A general constrained slice or Hamiltonian transition and proposals built from the current cloud need a proof of the appropriate balance and fluctuation estimates.
