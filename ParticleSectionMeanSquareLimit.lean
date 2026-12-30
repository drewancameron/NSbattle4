module

public import ParticleSectionMeanSquareBound
public import ParticleSectionMeanSquareAverage

/-! # Mean-square response at a deterministic horizon

An inverse-square tail at each time makes the exceptional part of the
integrated square bounded in record units. The projection then divides
this square by the population. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set Filter Topology
namespace ParticleReview.Growing
open Pool Location

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z L : X → ℝ} {F : ℝ → X → Ω → X} {H δ : ℝ} {p : ℕ}
    {f : X → ℝ} {B G : ℝ → X → ℝ} {K : ℝ}

private theorem square_limit {a : ℕ → ℝ} {C H : ℝ} (ha : ∀ n, 0 ≤ a n)
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      a n ≤ (2 * (H^2 * ((δ * Real.sqrt (population n))^2 +
        (C * population n)^2 * (18 / population n^2))) + 72) / population n) :
    Tendsto a atTop (𝓝 0) := by
  have ht : Tendsto population atTop atTop := by
    unfold population
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine tendsto_order.mpr ⟨fun _ hc => .of_forall fun n => hc.trans_le (ha n),fun ε he => ?_⟩
  let δ := Real.sqrt (ε / (4 * (H^2+1)))
  have hd : 0 < δ := by unfold δ; positivity
  have heq : 4 * (H^2+1) * δ^2 = ε := by
    unfold δ
    rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ (by positivity)]
  have hsmall : 2 * H^2 * δ^2 < ε / 2 := by linarith only [heq,sq_pos_of_pos hd]
  have hr : Tendsto (fun n => (36 * H^2 * C^2 + 72) / population n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  filter_upwards [h δ hd,hr.eventually_lt_const (half_pos he)] with n hn hε
  have hp : 0 < population n := by unfold population; positivity
  refine hn.trans_lt (lt_of_eq_of_lt ?_ ((add_lt_add hsmall hε).trans_eq (add_halves ε)))
  rw [mul_pow,Real.sq_sqrt hp.le]
  field_simp
  ring

namespace SectionRun
variable (S : SectionRun π μ ν D Q z F)
include S

theorem projection_square (E : SectionEquation D Q z f B H K)
    (hG : ∀ s ∈ Icc 0 H, ∀ x, G s x = Real.exp (-s) * f x + sectionPrimitive B H s x)
    (hg : ∀ s, Measurable (G s)) :
    let Y := fun n (ζ : DirectNoise X Ω n) =>
      sectionReport π z F f (NestedSampling.completed n H) ζ -
        sectionProjection π μ z F (G 0) (sectionCurve G) (NestedSampling.completed n H) ζ
    (∀ n, Integrable (fun ζ => (Y n ζ)^2) (directLaw π μ n)) ∧
    Tendsto (fun n => ∫ ζ, (Y n ζ)^2 ∂directLaw π μ n) atTop (𝓝 0) := by
  intro Y
  let C := 2 * (1 + H) * K + 4
  let R (n : ℕ) := responseError (n := n) π μ z F f B H
  let A (n : ℕ) (ζ : DirectNoise X Ω n) := (∫ s in Ioc 0 H, |R n s ζ|)^2
  let U (n : ℕ) (ζ : DirectNoise X Ω n) := (2 * A n ζ + 72) / population n
  have hH := E.horizon
  have hK := E.nonneg
  have hc n : 0 ≤ C * population n := by unfold C population; positivity
  have hi n : Integrable (A n) (directLaw π μ n) :=
    response_square_integrable _ hH (R n) (S.responseError_measurable E n)
      (S.responseError_bound E) (hc n)
  have hu n : Integrable (U n) (directLaw π μ n) :=
    (((hi n).const_mul 2).add (integrable_const 72)).div_const _
  have hm n : Measurable (Y n) :=
    (((measurable_row_total S.rank S.draw E.mark measurable_const).sub_const _).const_mul _).sub
      (S.measurable_projection hg H n)
  have hy n : Integrable (fun ζ => (Y n ζ)^2) (directLaw π μ n) := by
    refine (hu n).mono' ((hm n).pow_const 2).aestronglyMeasurable (ae_of_all _ fun ζ => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact S.projection_error_bound E hG ζ
  refine ⟨hy,square_limit (H := H) (C := C) (fun _ => integral_nonneg fun _ => sq_nonneg _)
    (fun δ hd => ?_)⟩
  filter_upwards [S.response_tail_sq E δ hd] with n hn
  have hp : 0 < population n := by unfold population; positivity
  have hsq := response_square_average (directLaw π μ n) hH (R n) (S.responseError_measurable E n)
    (S.responseError_bound E) (fun s hs => hn s ⟨hs.1.le,hs.2⟩)
    (mul_nonneg hd.le (Real.sqrt_nonneg _)) (hc n)
  refine (integral_mono (hy n) (hu n) (fun ζ => S.projection_error_bound E hG ζ)).trans ?_
  unfold U
  rw [integral_div,integral_add ((hi n).const_mul _) (integrable_const _),
    integral_const,probReal_univ,one_smul,integral_const_mul]
  exact div_le_div_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left hsq (by norm_num : (0:ℝ) ≤ 2)) le_rfl) hp.le

end SectionRun
end ParticleReview.Growing
