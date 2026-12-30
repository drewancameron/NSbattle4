# Lean interface for exact-section fluctuations

[Mathematical proof](section-gaussian.md) · [Response contracts](SectionResponseTargets.lean) · [Source contracts](SectionGaussianTargets.lean) · [Examples](CheckExtensions.lean#L4865) · [Sampler](section-laws.md#sampler-and-hypotheses) · [Handoff](next-session.md)

**30 December 2026.** Use the direct labelled law `Pool.directLaw π μ n`, $N=n+2$. For `T : Shared.Draws D Q z ρ ν` use `S := T.sectionRun h hu` with joint disintegration `h`, uniform measurable rank with law `hu`, and atomless conditional rank at every auxiliary. Then $\mu$ is `ρ.prod unitDraw`. No lower bound on section mass is required. A `Growing.SectionRun` can also be supplied directly with its own draw law, birth bound and ordering proof.

## Joint reports and covariance

[Public contracts](SectionJointTargets.lean) · [Examples](CheckExtensions.lean#L4938) · [Mean-square proof](section-gaussian.md#from-pointwise-errors-to-the-lean-limit)

A single call gives the joint law of a fixed list of totals and posterior averages. Use `q : Fin p → SectionCoordinate X` with entries `.total f hf bf` and `.posterior u hu bu`. Here `hf` and `hu` are measurability proofs and `bf` and `bu` are pointwise absolute bounds with an existential real constant. Every coordinate uses the **same row and event index**. Posterior coordinates also share one score $L$. Repetitions and singular covariance matrices are allowed.

The [matrix](../../ParticleSectionJointMatrix.lean) has entries $V_H(f_i,f_j)$ from the [variance formula](section-gaussian.md#statement-and-variance). Use the original mark for a total and $L(u-\pi(Lu)/\pi L)/\pi L$ for a posterior. `q.effective π L` gives that mark for one coordinate. `q.statistic z L j P` is the actual raw statistic and `q.centre π L` is its population target. [Linearity](../../ParticleSectionJointCurve.lean) and the [quadratic identity](../../ParticleSectionJointVariance.lean) reduce the joint law to scalar limits. The [diagonal check](../../ParticleSectionJointChecks.lean) recovers the earlier posterior variance.

| Call | Result |
|---|---|
| [`S.joint_deterministic hH hf bf`](../../ParticleSectionJointTotal.lean) | Joint law for `f : Fin p → X → ℝ` at $\lfloor NH\rfloor$. The proofs `hf,bf` apply to each index. |
| `S.joint_total hH hf bf hm hJ` | Joint law for the same totals at any common measurable index with `hJ : SectionConsistent π μ H J`. |
| [`S.joint_reports hH hL bL hp q hm hJ`](../../ParticleSectionJointReports.lean) | Mixed joint law with a bounded measurable score of positive mean `hp`. |
| [`S.joint_moments hH hL h0 bL hp q r hm hj`](../../ParticleSectionMeanSquareReports.lean) | Scaled bias of coordinate `q` and scaled covariance with `r`. Requires `h0 : ∀ x, 0 ≤ L x` and `hj : SectionFast π μ H J`. |
| [`S.total_moments hH hf bf hg bg hm hj`](../../ParticleSectionMeanSquareStops.lean) | Two arbitrary totals with the same index condition and no score input. |

A [consistent index](../../ParticleSectionIndices.lean) satisfies $J_N/N\to H$ in probability. [`SectionFast`](../../ParticleSectionMeanSquareIndex.lean) strengthens this to $N\Pr(|J_N/N-H|\ge\epsilon)\to0$ at each fixed $\epsilon>0$. Use `section_fast_deterministic π μ hH`, `stop.fast` or `stop.fast_deadline b hb`. The [projection](../../ParticleSectionMeanSquareLaw.lean) is now proved in mean square by `S.total_projection_L2 hH hf bf`. For a general fast index, `S.coordinate_projection` compares the observed scaled coordinate to the deterministic projection of its effective mark, including for a posterior.

### Strict searches and growing pools

Obtain `stop` using [the score support condition](section-laws.md). For `h0 : ∀ x, 0 ≤ L x`, the two calls below use the same crossing. The moment call reads **unscaled** reports $T,U$ and returns $\sqrt N(\mathbb E T-t)\to0$ and $N\operatorname{Cov}(T,U)\to V_H$. Repeat a coordinate to get its variance or swap the pair for the second bias.

| Call | Uncapped search | Finite deadline |
|---|---|---|
| `stop.joint_reports S q` | `.2.1` | `.2.2 b hb` |
| `stop.joint_moments S h0 q₁ q₂` | `.1` | `.2 b hb` |
| [`tracks.joint_reports S stop q`](../../ParticleSectionJointPool.lean) | `.2.1` | `.2.2 b hb` |
| [`tracks.joint_moments S stop h0 q₁ q₂`](../../ParticleSectionMeanSquarePool.lean) | `.1` | `.2 b hb` |

In the two joint law calls `.1` proves positive semidefiniteness. Use `hb : ∃ t > H, ∀ᶠ n in atTop, t ≤ b n`. For growing pools take `S := T.sectionRun h hu` and obtain `⟨H,stop,poolStop,tracks⟩` from [`T.section_laws h hu hm hL h0 bL ha ha1 hs hδ`](../../ParticleSectionEndpoint.lean). With `hm := Shared.subpower_lower false` the pool has $\lfloor N\exp((\log N)^{3/4})\rfloor$ fresh draws. This gives the joint weak limit. Use `true` and $\lfloor N^2\exp((\log N)^{3/4})\rfloor$ for the law, scaled bias and covariance. More generally the [two rate conditions](section-gaussian.md#6-growing-pools-and-checks) suffice. The [scalar call](../../ParticleSectionJointMarginal.lean) is `tracks.gaussian S stop hu bu`.

On the folded square, the quarter mark jumps at the limiting cut for tolerance one. The first coordinate below is its total and the second is its posterior under the half score.

```lean
import ParticleExtensions
open NestedSampling ParticleReview MeasureTheory ProbabilityTheory Filter
open ParticleReview.Growing ParticleReview.Location ParticleReview.Pool
open ParticleReview.Shared ParticleReview.Shared.Square
open ParticleReview.Pool.Square (rank)
attribute [local irreducible] Pool.pickIndex Pool.pick

private noncomputable def pair (i : Fin 2) : SectionCoordinate (ℝ × ℝ) :=
  if i = 0 then .total quarterMark measurable_quarterMark ⟨1,abs_quarterMark⟩
  else .posterior quarterMark measurable_quarterMark ⟨1,abs_quarterMark⟩

example :
    implementation.PoolJoint prior (subpowerPool false) halfScore pair
      (History.index rank halfScore 1)
      (sectionJointMatrix prior Shared.Square.D Shared.Square.Q rank halfScore pair (Real.log 4)) := by
  rw [← plateau_one.1]
  exact ((subpower false one_pos).joint_reports run (stopped_sections one_pos) pair).2.1

example :
    let C := sectionResponseCov prior Shared.Square.D Shared.Square.Q rank
      ((pair 0).effective prior halfScore) ((pair 1).effective prior halfScore) (plateauTime 1)
    implementation.PoolMoments prior (subpowerPool true) halfScore (pair 0) (pair 1)
      (History.index rank halfScore 1) C :=
  ((subpower true one_pos).joint_moments run (stopped_sections one_pos) halfScore_nonneg
    (pair 0) (pair 1)).1
```

## Higher mixed moments

[Proof of the bounds](section-gaussian.md#higher-moments-on-the-labelled-rows) · [Public contracts](SectionHigherTargets.lean) · [Examples](CheckExtensions.lean#L5026)

Choose a list `q : Fin p → SectionCoordinate X` and a selection `j : Fin k → Fin p`. The product uses the **centred, root-population scaled** coordinates. For example, `![0, 1, 0, 1]` selects the product of the squares of the first two coordinates. The limit is its integral under the same multivariate Gaussian as in `S.joint_reports`. The empty product is one.

For the [exact sampler](../../ParticleSectionHigherLaw.lean), use `(stop.mixed_reports S h0 q).1 j` at the first strict hit or `(stop.mixed_reports S h0 q).2 b hb j` through a deadline. The result gives integrability on each row, integrability under the Gaussian, and convergence of expectations. Select `.2.2` for convergence alone. Both calls allow each fixed degree with the same sampler.

For a general measurable index, use `hm : ∀ n, Measurable (J n)`, `hJ : SectionConsistent π μ H J` and `hc : SectionCapped π μ J`. The [cap condition](../../ParticleSectionHigherIndex.lean) requires one fixed $T\ge0$ with $N^a\Pr(J_N>\lfloor NT\rfloor)\to0$ for every natural $a$. It says nothing about the speed of convergence inside the cap. At deterministic time use `section_capped_deterministic π μ hH`. The searches supply `stop.tail_cap` and `stop.tail_cap_deadline b hb`.

| Call | Conclusion |
|---|---|
| `S.mixed_totals hH hv bv hm hJ hc j` | Mixed moment for bounded totals without a score. |
| `S.mixed_reports hH hL bL h0 hd q hm hJ hc j` | Mixed moment for the actual reports with $L\ge0$ and `hd : 0 < ∫ x, L x ∂π`. |
| [`S.total_projection_Lp hH hf bf hm hJ hc hr`](../../ParticleSectionHigherError.lean) | Row integrability and convergence to zero of the absolute projection error to power `r : ℝ` for `hr : 0 < r`. |
| `S.coordinate_projection_Lp hH hL bL h0 hd a hm hJ hc hr` | The same comparison for one `a : SectionCoordinate X` with its effective mark. |
| `stop.projection_Lp S h0 a hr` | Select `.1` or `.2 b hb`, then `.2` for the limit. The projection always stops at the deterministic crossing. |

For [growing pools](../../ParticleSectionHigherPool.lean), choose a natural $d$ with $k\le 2d$. The stopped-event comparison `ht : T.TracksOrder d π m L δ` costs $o(N^{-d})$. Apply `ht.mixed_reports S stop h0 q j hk`, then `.1` or `.2 b hb`. To construct this comparison with `T.tracks_order`, use `[MeasurableEq X]` and `[∀ w, NullSingletonClass ((Q w).map z)]`. The same assumptions apply to `T.mixed_superpower`. The [explicit sequence](../../ParticleSectionHigherSize.lean) `orderPool d` uses $\lfloor N^{d+1}\exp((\log N)^{3/4})\rfloor$ fresh draws. The following fourth-moment example uses one total and one posterior at the same strict hit on the folded square.

```lean
import ParticleExtensions
open NestedSampling ParticleReview MeasureTheory ProbabilityTheory Filter
open ParticleReview.Growing ParticleReview.Location ParticleReview.Pool
open ParticleReview.Shared ParticleReview.Shared.Square
open ParticleReview.Pool.Square (rank)
attribute [local irreducible] Pool.pickIndex Pool.pick

private noncomputable def reports (i : Fin 2) : SectionCoordinate (ℝ × ℝ) :=
  if i = 0 then .total quarterMark measurable_quarterMark ⟨1,abs_quarterMark⟩
  else .posterior quarterMark measurable_quarterMark ⟨1,abs_quarterMark⟩

example :
    implementation.PoolMixedMoment prior (orderPool 2) halfScore reports ![0, 1, 0, 1]
      (History.index rank halfScore 1)
      (sectionJointMatrix prior Shared.Square.D Shared.Square.Q rank halfScore reports (Real.log 4)) := by
  rw [← plateau_one.1]
  have stop := stopped_sections one_pos
  have ht := implementation.tracks_order 2 run stop (orderPool_lower 2 _)
  exact (ht.mixed_reports run stop halfScore_nonneg reports ![0, 1, 0, 1] (by decide)).1
```

If `hm : ∀ l : ℕ, ∀ᶠ n in atTop, population n ^ l ≤ (m n : ℝ) + 1`, use `T.mixed_superpower S stop hm h0 q j` for all fixed products with that single sequence. These are sufficient growth conditions. The comparison only controls observations determined through the first strict hit.

## Original total and posterior

Use `hf : Measurable f` and `hb : ∃ C : ℝ, ∀ x, |f x| ≤ C`. The input can be signed and the bound can exceed one. The [public contracts](SectionResponseTargets.lean) need no supplied response hypothesis.

| Call | Conclusion |
|---|---|
| [`S.deterministic_response hH hf hb`](../../ParticleSectionResponse.lean) | `SectionResponse` on the direct row at `NestedSampling.completed n H`, including $H=0$. |
| [`S.total_projection hH hf hb ε hε`](../../ParticleSectionResponseProjection.lean) | The scaled centred completed total differs from the projection of the backward curve by a term vanishing in probability. This is the probability version of (6). |
| [`S.gaussian_deterministic hH hf hb`](../../ParticleSectionResponse.lean) | The original scaled report converges to a centred Gaussian with variance `sectionResponseVariance π D Q z f H`. |
| [`S.gaussian_total hH hf hb hm hJ`](../../ParticleSectionResponse.lean) | The same marginal limit at a measurable index $J_N$ with $J_N/N\to H$ in probability. |
| [`stop.gaussian_total S hf hb`](../../ParticleSectionResponseReports.lean) | The original total at the first strict hit and at every finite deadline eventually beyond the crossing by a fixed positive margin. |
| [`stop.gaussian_posterior S hu bu`](../../ParticleSectionResponseReports.lean) | The centred scaled ratio at both searches. Its variance is the response variance of $L(u-\pi(Lu)/\pi L)$ divided by $(\pi L)^2$. |

For both stopped calls, use `.1` for the uncapped search and `.2 b hb'` for a deadline with `hb' : ∃ t > H, ∀ᶠ n in atTop, t ≤ b n`. The [folded square examples](CheckExtensions.lean#L4865) include the quarter mark whose jump is exactly at the limiting cut. The stopped total includes the replacement at the hit. A zero denominator gives posterior value zero.

```lean
import ParticleExtensions
open NestedSampling ParticleReview MeasureTheory ProbabilityTheory
open ParticleReview.Growing ParticleReview.Pool

example {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z f : X → ℝ} {F : ℝ → X → Ω → X} {H : ℝ}
    (S : SectionRun π μ ν D Q z F) (hH : 0 ≤ H)
    (hf : Measurable f) (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    let G := sectionBackwardCurve D Q z f H
    SectionResponse π μ D Q z F f G (fun n _ => NestedSampling.completed n H) ∧
    SectionGaussian π μ (fun n ζ => sectionReport π z F f (NestedSampling.completed n H) ζ)
      (variance (G 0) π + curveVariance π z H G) :=
  ⟨S.deterministic_response hH hf hb, S.gaussian_deterministic hH hf hb⟩
```

## Identifying the backward curve

[The solution](../../ParticleSectionPrimitiveUnique.lean) satisfies $B_s=e^{-s}(T_{r(s)}-C_{r(s)})f+T_{r(s)}P_s$, where $r(s)=e^{-s}$ and $P_s=\int_s^H B_u\,du$. The strict masks force $B_u(x)=0$ when $z(x)\ge r(u)$. For $|B|\le K$ this gives $|P_s(x)|\le K e^H(r(s)-z(x))_+$. Thus the [shell derivative](../../ParticleSectionPrimitiveShell.lean) of the cut integral of $P_s$ is zero at $r(s)$, even at time zero. The proof of the comparison uses the [quadratic strip estimate](../../ParticleSectionResponseEdge.lean) directly. No derivative of the original mark is needed.

Use `obtain ⟨K,V⟩ := sectionIntegrand_spec D Q S.rank hH hf hb` for the selected solution. For any explicit solution `V : SectionVolterra D Q z f B H K`, `V.curve_eq S.rank hs x` gives $G_s(x)=e^{-s}f(x)+P_s(x)$ on $[0,H]$. [Uniqueness](../../ParticleSectionPrimitiveUnique.lean) makes the choice immaterial there. [The curve](../../ParticleSectionResponseCurve.lean) is extended constantly at the endpoints. The initial term uses $G_0$ and birth $i+1$ uses $G_{(i+1)/N}$.

[`S.replace_cut`](../../ParticleSectionReplace.lean) controls the two changes of centred mask for a single deterministic time and mark with failure probability at most $N^{-2}$. [The local estimate](../../ParticleSectionResponseTail.lean) gives failure probability at most $18/N^2$ after also accounting for the mesh and cut. [Integration](../../ParticleSectionResponseIntegral.lean) uses the measurable error at each time. [The finite exchange](../../ParticleSectionExchange.lean) and [final partial cell](../../ParticleSectionResponseTransfer.lean) yield the projection. The proof scales both marks internally and [restores the original variance](../../ParticleSectionResponseScale.lean). [Checks](../../ParticleSectionResponseChecks.lean) recover the initial variance at zero and the discounted formula for preserved marks.

The scalar calls give marginal weak limits. Use the joint and moment calls above for cross-covariances. The live-mark problem at a discontinuous shell is separate.

## Source and compensation results

| Result | What it controls |
|---|---|
| [`S.root hH`](../../ParticleSectionRoot.lean) | One deterministic measurable unit mark. A constant chosen before the mark controls the centred record, cut and next prediction at all completed indices through $H$. The tail is $14e^{-v}$ at a constant times $(1+v)\sqrt N$ in record units. |
| [`S.small_tests`](../../ParticleSectionSmallTests.lean) | Every member of a finite deterministic family with polynomial cardinality and $\pi\lvert g\rvert\le M\log N/\sqrt N$, simultaneously through the horizon. For every $\epsilon>0$, errors at least $\epsilon\sqrt N$ have probability $o(N^{-p})$ for each natural $p$. |
| [`S.driving`](../../ParticleSectionDriving.lean) and [`S.driving_index`](../../ParticleSectionRandom.lean) | Initial empirical fluctuation plus a triangular array of centred birth marks. The initial test is in $L^2(\pi)$, event marks are unit bounded, and the deterministic variance sum must converge. The initial variance adds to its limit. |
| [`S.source_index`](../../ParticleSectionRandom.lean) | The unweighted centred source divided by $\sqrt N$. Its variance is `variance f π + sectionVariance π z H f`. |
| [`S.compensated` and `S.preserved`](../../ParticleSectionGaussian.lean) | Subtract `discountDrift` from the scaled centred total for a Gaussian law with variance `variance f π + discountVariance π z H f`. If `sectionStep D Q z a f x = f x` at every $a,x$ with $z(x)\le a$, the original total has this law. |
| [`S.total_window`](../../ParticleSectionReduction.lean) | The original scaled report at any consistent index differs from its deterministic-time value by a term vanishing in outer probability. No adaptedness assumption on the index. |

The compensated quantity uses conditional predictions. It is a term in the proof and generally cannot be read from a standard sampler log. `SectionGaussian` means a marginal weak Gaussian limit with zero mean. It permits variance zero. The table makes no assertion about convergence of actual moments.

The following calls work on the folded square with arbitrarily small positive sections. At tolerance one the crossing is $\log 4$. `.1` selects the uncapped search. `.2 b hb` selects the finite search. Within either result `.1` is the source, `.2.1` the compensated report and `.2.2` a function of the preservation proof.

```lean
import ParticleExtensions
open NestedSampling ParticleReview MeasureTheory ProbabilityTheory Filter
open ParticleReview.Growing ParticleReview.Shared ParticleReview.Shared.Square
open ParticleReview.Location ParticleReview.Pool
open ParticleReview.Pool.Square (rank)
attribute [local irreducible] Pool.pickIndex Pool.pick

example :
    let F := exactDraw draw implementation.G
    SectionGaussian prior (unitDraw.prod unitDraw)
      (fun n ζ => source prior (unitDraw.prod unitDraw) rank F quarterMark
        (History.index rank halfScore 1 n (directHistory rank F n ζ)) ζ /
          Real.sqrt (population n))
      (variance quarterMark prior + sectionVariance prior rank (Real.log 4) quarterMark) := by
  rw [← plateau_one.1]
  exact ((stopped_sections one_pos).limits run measurable_quarterMark abs_quarterMark).1.1
```

Run `lake env lean research/particle-landscape/SectionHigherTargets.lean`, `lake env lean research/particle-landscape/SectionResponseTargets.lean` and `python3 -B research/particle-landscape/check_section_gaussian.py`. The exact checks include the refreshed-sign strip integrals and both sign variances.
