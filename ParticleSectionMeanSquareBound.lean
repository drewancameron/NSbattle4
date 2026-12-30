module

public import ParticleSectionResponse

/-! # Squared error in the direct projection of a completed total

The width correction and the incomplete final cell together cost at most
six in record units. The prediction drift cancels before squaring. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
namespace ParticleReview.Growing
open Pool

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z f : X → ℝ} {F : ℝ → X → Ω → X} {B G : ℝ → X → ℝ} {H K : ℝ}

namespace SectionRun
variable (S : SectionRun π μ ν D Q z F)
include S

theorem measurable_projection (hg : ∀ s, Measurable (G s)) (H : ℝ) (n : ℕ) :
    Measurable (fun ζ : DirectNoise X Ω n =>
      sectionProjection π μ z F (G 0) (sectionCurve G) (NestedSampling.completed n H) ζ) :=
  (measurable_sectionInitial π (hg 0) n).add
    (measurable_sectionNoise μ S.rank S.draw (sectionCurve G) (fun _ _ => hg _) H n)

/-- A pathwise bound at the original completed index, including horizon zero. -/
theorem projection_error_bound (E : SectionEquation D Q z f B H K)
    (hG : ∀ s ∈ Icc 0 H, ∀ x, G s x = Real.exp (-s) * f x + sectionPrimitive B H s x)
    {n : ℕ} (ζ : DirectNoise X Ω n) :
    let J := NestedSampling.completed n H
    (sectionReport π z F f J ζ -
      sectionProjection π μ z F (G 0) (sectionCurve G) J ζ)^2 ≤
        (2 * (∫ s in Ioc 0 H, |responseError π μ z F f B H s ζ|)^2 + 72) /
          population n := by
  intro J
  let T := sectionReport π z F f J ζ
  let P := sectionProjection π μ z F (G 0) (sectionCurve G) J ζ
  let A := sectionProjection π μ z F f (discounted f) J ζ + discountDrift μ z F f J ζ
  let R := ∫ s in Ioc 0 H, |responseError π μ z F f B H s ζ|
  have hw : |T - A| ≤ 2 / Real.sqrt (population n) := total_discount π μ z F f J ζ E.unit
  have hb : |A - P| ≤ (R + 4) / Real.sqrt (population n) := by
    rw [abs_sub_comm, show A = _ + _ from rfl, ← sub_sub]
    exact S.response_transfer_bound E hG (S.responseStep_bound E) ζ
  have hn : 0 < population n := by unfold population; positivity
  have he := (abs_sub_le T A P).trans (add_le_add hw hb)
  rw [← add_div] at he
  have hs := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs,div_pow,Real.sq_sqrt hn.le] at hs
  exact hs.trans (div_le_div_of_nonneg_right (by linarith only [sq_nonneg (R - 6)]) hn.le)

end SectionRun
end ParticleReview.Growing
