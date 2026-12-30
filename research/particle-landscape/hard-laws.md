# Hard ellipsoids fitted on physical survivors

29 December 2026 · [Acceptance proofs](HardTargets.lean) · [Public calls](CheckExtensions.lean#L4131) · [Earlier tapered proposal](gate-laws.md) · [Recheck](next-session.md#recheck-from-the-project-root)

Each attempt starts with an independent redraw from the full working prior. The covariance fitted after a death determines which proposed displacements pass the ellipsoid test. A single displacement can switch abruptly from accepted to rejected. The proof bounds the **probability** of such a switch under one proposal, uniformly in the starting point. This gives stopped central limit theorems for bounded totals and posterior contrasts on the uniform square, every fixed measurable truncation of positive area and [the whole plane with a bounded density](#whole-plane-priors-and-heavy-tails).

There is a separate finite-population result. With three labels and one attempt on the curved ridge, even the law of the first replacement **after** the strict rank test can escape every finite menu in a prescribed countable collection. The [conditioning](#the-first-replacement-given-the-parent) matters.

**Follow-up.** The [location walk](location-laws.md) fits the displacement density itself. The proof retains its determinant, handles the boundary hold and identifies the joint law of the direct sampler's recorded history. Its separate inverse-orientation example treats two strict attempts.

## Which sampler the theorem covers

Let $\pi$ be uniform on $(0,1)^2$, or its conditional law $\pi_A$ on a fixed measurable region $A$ of positive mass. Use $N=n+2$ independent initial labels. At event $k+1$ a fresh order chooses one victim among labels with maximal rank. Keep every other label, including ties. Compute the two-coordinate empirical covariance $C$ of the $N-1$ survivors, with divisor $N-1$. Freeze
$$
P=\frac{C}{\tau+\operatorname{tr} C},\qquad \tau>0,
$$
before the uniform parent draw and for all $T>0$ attempts. At each attempt from $a$, independently redraw $b$ from the same prior. Move precisely when both
$$
(b-a)^\top(I+2P)(b-a)<1,\qquad z(b)<z(\text{victim})
$$
hold. Otherwise stay at $a$. Use the position after $T$ attempts as the birth. The ellipsoid shortens along high-variance directions. The algorithm spends one draw per attempt and keeps the rejected mass at the current position. Sampling a normalised displacement inside the ellipse would give a different kernel.

For an atomless score law use $z(a)=\pi\{L>L(a)\}$. For an arbitrary measurable bounded nonnegative score with $\pi(L>0)>0$, use a carried uniform tie coordinate and
$$
z(a,v)=\pi\{L>L(a)\}+v\pi\{L=L(a)\}.
$$
The redraw proposes a fresh pair even if the proposed physical point equals the seed. The gate and fit use physical coordinates. Rejection retains the entire old pair. All prior expressions, including this rank and the population covariance on the strict cut, use $\pi_A$ in the truncated case. The region can be disconnected or have an irregular boundary.

## Lean calls

Import `ParticleExtensions` and open `NestedSampling ParticleReview`. Use `hm : 0 < m` for the attempt count. The curved example uses $L(x,y)=1+\exp(-64|y-x^2|)$ on the untruncated square. With a fixed positive ridge `hτ` and a measurable bounded mark certified by `hu` and `bu`, the following calls use a common crossing.

```lean
obtain ⟨D,h,draw,raw,regular,levels⟩ := CurvedRidge.physical_hard hm
obtain ⟨δ,hδ,stopRaw,allRidges⟩ := levels (1/8) (by norm_num) (by norm_num)
have stop := allRidges hτ
obtain ⟨V,W,hV,hW,both⟩ := CurvedRidge.hard_reports h hτ stop hδ hu bu
have fitted := both (CurvedRidge.physicalBallFit hτ) (.inl rfl)
have reference := both (Menu.clock (ℝ × ℝ) (CurvedRidge.physicalBallClock hτ)) (.inr rfl)
have rawLaw := Hard.raw_reports h stopRaw hδ hu bu
```

The two components of `fitted` give the original reports and the reports under any admissible deadline. Within each, the first report is the total and the second the posterior. The same holds for `reference`. `rawLaw` concerns the separate band-indicator fit described below. The [band result](../../ParticleHardSquare.lean) permits every half-width $0<w<1/2$, including the narrow band at $1/128$.

| Call | What it supplies |
|---|---|
| [`Hard.truncated_reports hA ha hL h0 hb hpos hm`](../../ParticleHardEndpoint.lean) | One physical simulator for all positive ridges and tolerances. For each tolerance one crossing works for every positive ridge and bounded mark. The [report centres](HardTargets.lean#L190) integrate over the conditional prior on physical points. |
| [`Hard.truncated_ridge_reports hA ha hm`](../../ParticleHardEndpoint.lean) | With the atomless ridge score, one crossing works for raw and regularised physical covariance. Their variances may differ. [Public statement](HardTargets.lean#L221). |
| [`Hard.truncated_ridge hA ha hm` and `Hard.truncated_score hA ha hL h0 hb hpos hm`](../../ParticleHardPrior.lean) | The comparison objects on a restricted square, respectively without and with a carried tie. `ha` is positive prior mass of $A$ and `hpos` is positive conditional mass of $\{L>0\}$. |
| [`Hard.score_square hL h0 hb hpos hm`](../../ParticleHardSquare.lean) | Full square with score atoms. [`HardTargets.augmented`](HardTargets.lean#L66) removes the tie coordinate from reported centres. |
| [`Hard.atomlessCLT π hL h0 hb hm` and `Hard.scoreCLT π hL h0 hb hpos hm`](../../ParticleHardInference.lean) | Independent redraw on a standard Borel prior. Supply a symmetric screen and an averaged bound for that prior. |

## Whole-plane priors and heavy tails

[`Hard.density_reports`](../../ParticleHardFeatures.lean) assumes a probability measure $\pi\le C\,\mathrm{volume}$ on $\mathbb R^2$ for some finite $C>0$. It requires no bound on the support or moment of the physical point. Keep the bounded score, positive mass above zero, carried tie and independent redraw. The proof [translates the shell](../../ParticleHardDensity.lean) before applying density domination. Its area is finite because **displacements** on which decisions differ lie in the box. This gives the constant $64C$ on the entire plane. `Hard.volume_averaged` also permits a seed-dependent moving part dominated away from the diagonal. Such a base walk still needs its own simulation and projection proof.

For a fixed clipping radius $b>0$ use the two features $x_j\mapsto\max(-b,\min(b,x_j))$. This fits the covariance of **clipped coordinates**, including in the reference. Every displacement test still uses the original points. For example two points beyond the same clipping corner can have identical features and be more than one unit apart. Their clipped features have zero covariance and the move fails the physical gate.

```lean
obtain ⟨D,h⟩ := Hard.density_reports π hc hd hL h0 hf ha hm
obtain ⟨t,ht,law⟩ := h hδ
obtain ⟨hx,bx⟩ := Hard.clip_feature measurable_fst hb π
obtain ⟨hy,by'⟩ := Hard.clip_feature measurable_snd hb π
obtain ⟨raw,regular⟩ := law hx hy bx by'
have rawReports := raw.2 hu bu
have ridgeReports := (regular hτ).2 hu bu
```

Here `hc` and `hd` certify the density bound, `hf` bounds the score and `hb` is positivity of the clipping radius. [`HardTargets.clipped`](HardTargets.lean#L273) expands the reports and [the public example](CheckExtensions.lean#L4214) extracts the common crossing. More generally [`Hard.ScoreLaws`](../../ParticleHardFeatures.lean) fixes a simulator, then a crossing for each positive tolerance, then permits **any** two fixed measurable square-integrable features, raw or regularised covariance and every bounded physical mark. It gives pointwise asymptotics for each such choice. It does not justify clipping radii varying with population size or chosen by inspecting the same run. `Hard.conditional_laws` gives this interface under truncation, and `Hard.score_reports` takes the averaged estimate directly.

## What converges

Write $r_k=e^{-k/N}$ and $D_k(u)=\sum_{j=1}^k(r_{j-1}-r_j)u(X_j^{\rm dead})$. Add the post-replacement live mean to form $Y_k(u)=D_k(u)+r_k\bar u_k$. Each algorithm uses its own first $J\ge1$ satisfying $r_J\bar L_J<\delta D_J(L)$. Equality continues the search. On a miss index zero gives the initial mean. The posterior is zero at a zero denominator. A deadline search uses its last completed index on a miss.

For fixed $\delta>0$, $J/N$ tends in probability to the unique positive $t$ solving
$$
(1+\delta)\int_{z<e^{-t}} L\,d\pi=\delta\pi L.
$$
With a carried rank, integrate over the pair on the left. The reference fits to the population on the strict cut at each time $k/N$. For each bounded measurable $u$, use $Y_J(u)$ with centre $\pi u$ or $Y_J(Lu)/Y_J(L)$ with centre $\pi(Lu)/\pi L$. For each report $R$ and its centre $c$, [`Mix.Report`](../../ParticleMixRare.lean) gives
$$
\sqrt N(R-c)\Rightarrow\mathcal N(0,V),\qquad
\sqrt N(\mathbb E R-c)\to0,\qquad N\operatorname{Var}(R)\to V.
$$
One $V\ge0$ per report works for the fitted rule, the reference and deterministic deadlines $\lfloor N b_n\rfloor$ with $b_n$ eventually above $t$ by a fixed positive margin. These are marginal laws. They imply neither a negligible coupled difference nor a fitted error bar. Use $u=L$ in the total for evidence.

For the positive ridge, [`CurvedRidge.hard_walk_stopped h.projects hτ stop ε hε`](../../ParticleHardSquare.lean) uses the fresh deletion order for event $J+1$. Its strict walk product approaches the reference product at $t$ in outer probability, simultaneously over all seeds, measurable $[0,1]$ rewards and **common** cutoffs.

## The estimate that replaces pointwise continuity

For a jointly measurable symmetric acceptance probability $g_p(a,b)$, [`Hard.Averaged G R B`](../../ParticleHardMean.lean) requires
$$
\int |g_p(a,b)-g_q(a,b)|\,R(a,db)\le B\|p-q\|_\infty
$$
for all parameters and every seed $a$, with the same bound for each base attempt. The hard decision uses [`Hard.level`](../../ParticleHardLevel.lean), $F_p(d)=2\,\mathrm{form}_p(d)-\|d\|_2^2$. On the full parameter cube accept only for $d\in[-1,1]^2$ and $F_p(d)<1$. For a [realised covariance](../../ParticleHardGate.lean) the box is redundant and $F_p(d)=d^\top(I+2P)d$. Equality rejects.

1. [`Hard.annulus_volume_eight`](../../ParticleHardAnnulus.lean) bounds the area in the box of $|F-1|\le\eta$ by $8\eta$ for any continuous quadratic-homogeneous $F$. For $0<\eta<1$, shrink the sublevel $F\le1+\eta$ inside the box by $1-\eta$. Its image lies strictly below $1-\eta$ and its area is $(1-\eta)^2$ times the original. The remaining area is at most $4(1-(1-\eta)^2)$. Arbitrarily small positive widths handle zero. For $\eta\ge1$ the entire box suffices.
2. On that box $|F_p-F_q|\le8\|p-q\|_\infty$. A switch is inside this closed shell. Translating by the seed and restricting to the square gives [`Hard.change_bound`](../../ParticleHardVariation.lean) with $B=64$, including seeds outside the square. Conditioning gives [`Hard.truncated_averaged`](../../ParticleHardTruncate.lean) with $B=64/\pi(A)$. There is no uniform claim as $\pi(A)$ tends to zero. `Hard.averaged_of_density` gives $64C$ if the moving part is dominated by $C$ times the uniform square prior on sets excluding the seed. Arbitrary holding mass at the seed is harmless.
3. A [strict step](../../ParticleHardStep.lean) on a measurable test with $|f|\le1$ costs at most $2B\|p-q\|_\infty$. Iterating gives a factor $T$, the [polynomial grid](../../ParticleHardMean.lean) and the [ordered majorant](../../ParticleGateEnvelope.lean) with multiplier $2^T$. For $[0,1]$ rewards, if the averaged discrepancy at every attempt and seed is at most $0\le e\le1$, the [physical product error](../../ParticleHardProduct.lean) is at most $1-(1-e)^T\le Te$.
4. The [base lift](../../ParticleHardRedraw.lean) redraws on the auxiliary space and encodes the proposal. `D.Projects` requires the mapped proposal law at **every** auxiliary seed. The rank identity only needs the common set of full measure. For other base walks the domination estimate alone leaves this projection obligation and the lift to be proved. [`D.screened G`](../../ParticleGateLift.lean) fixes one simulation before the choice of parameter. Use `h.compare_integrable G hB hg hf bf hc` for a continuous function of integrable features, `h.compare_matrix G hB hg hx hy bx by' hτ` for a ridge and `h.compare_raw G hB hg hx hy bx by'` for the raw shape. [`h.projects.reports`](../../ParticleHardReports.lean) packages the stopped conclusions.

The pointwise Lipschitz interface `Gate.FilterFamily` and `D.gated` remain available. Lower-level simulation calls such as `Gate.draw`, `Gate.draw_law`, `Gate.draw_coupling` and `D.gateSchedule` now take a [`Gate.Screen`](../../ParticleHardScreen.lean). An existing `FilterFamily` converts automatically through `G.toScreen`.

## Two different discontinuities

- **Boundary atom.** [`Hard.Atom.realized`](../../ParticleHardAtom.lean) uses three labels and a second-coordinate rank. The two survivors are $(1/8,1/2)$ and $(1/8+3v/4,1/2)$ for $0<v\le1$. With ridge $99/448$ the displacement $(3/4,0)$ passes for $0<v<1$ and fails at $v=1$. [`Hard.Atom.not_averaged`](../../ParticleHardEndpoint.lean) rules out every finite averaged constant if some seed has positive proposal mass at that translated displacement. This is a limitation of the estimate. It makes no claim of CLT failure or positive probability of these exact clouds.
- **Zero trace.** The raw example fits the same band indicator twice and uses physical displacements. Divide the covariance by its trace when positive and take $P=0$ at zero trace. The increment $P$ is the projection onto the diagonal before $t_0=\mathrm{bandTime}(1/8)$ and zero from $t_0$ onward. For the seed $(7/8,3/4)$ the reference probability of reaching $(1/4,3/8)\times(1/8,3/16)$ jumps from zero to exactly $1/128$. [`Hard.support_jump_cut`](../../ParticleHardJump.lean) retains this jump for a fixed strict cutoff at least $e^{-t_0}$. [`HardTargets.jump_reports`](HardTargets.lean#L247) applies `Hard.raw_reports` and allows the report crossing at $t_0$ itself. The next fitted matrix need not be controlled at that single time.

## The first replacement given the parent

Use the untruncated ridge, a positive ridge parameter, $N=3$ and $T=1$. Fix a countable collection of finite menus of kernels $K_{\ell j}$ **before** the run. Reveal the initial cloud, the fresh deletion order and the chosen parent slot. [`Hard.birthLaw`](../../ParticleHardBirth.lean) integrates the remaining attempt noise, including both rejection tests. [`Hard.condDistrib_birth`](../../ParticleHardConditional.lean) identifies this kernel almost surely with the conditional distribution of the native first birth.

[`HardTargets.conditional`](HardTargets.lean#L145) gives a measurable event of probability at least $1/524288$. Almost surely on this event, for every menu and every set of nonnegative weights, there is a measurable set $V$ in the strict victim cut, inside the $3/8$ band, excluding the actual parent $a$, on which the birth law and $\sum_j w_j K_{\ell j}(a,\cdot)$ disagree on positivity. Weights may use the revealed cloud, order, parent and cutoff. The test set may depend on those weights.

To see the mechanism, put label zero in the outer rank region $z\ge r(\mathrm{bandTime}(3/8))$ of mass at least $1/4$, and labels one and two in $(0,1/16)^2$ of mass $1/256$ each. Every order removes zero. Parent slot zero selects label one with probability $1/2$. For that seed $a$ and second survivor $b$, put $d=a-b$. The [diagonal level](../../ParticleHardPair.lean)
$$
2+\frac{2(d_1+d_2)^2}{4\tau+d_1^2+d_2^2}
$$
has no atoms as $b$ varies. The [diagonal ray](../../ParticleHardRay.lean) identifies this level from positivity on open sets inside the band. A menu of size $l$ admits at most [$2^l$ active subsets](../../ParticleHardPatterns.lean). The proof uses a [countable basis](../../ParticleHardMeasurable.lean) for measurability and intersects tests with a deterministic strict rank cut, since the menu may charge prior-null sets. Removing the exceptional pairs costs zero probability. The [event bound](../../ParticleHardEvent.lean) is $(1/4)(1/256)^2(1/2)$.

This result conditions on the selected parent and concerns one attempt. Averaging over parents or composing several strict moves changes the question. Separately, [`Hard.first_attempt_not_mixture`](../../ParticleHardSeparation.lean) applies for $N\ge3$ and every positive attempt count to the fitted attempted kernel at the first event **before** the strict test, almost surely, when the weights are common across prior-almost-every seed.
