module

public import ParticleSectionResponse
import all ParticleSectionResponseScale

/-! # Projection of the original completed total at a deterministic horizon

The comparison holds on the original labelled noise. It includes the
initial cloud, exact deletion widths, and every completed birth through
the horizon. No scaling of the mark appears in the conclusion. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set Filter Topology
namespace ParticleReview.Growing
open Pool

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z f : X → ℝ} {F : ℝ → X → Ω → X} {H : ℝ}

namespace SectionRun
variable (S : SectionRun π μ ν D Q z F)
include S

private theorem projection_of_equation {B G : ℝ → X → ℝ} {K : ℝ}
    (E : SectionEquation D Q z f B H K)
    (hG : ∀ s ∈ Icc 0 H, ∀ x, G s x = Real.exp (-s) * f x + sectionPrimitive B H s x)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => (directLaw π μ n).real {ζ |
      ε ≤ |sectionReport π z F f (NestedSampling.completed n H) ζ -
        sectionProjection π μ z F (G 0) (sectionCurve G) (NestedSampling.completed n H) ζ|})
      atTop (𝓝 0) := by
  have ht : Tendsto population atTop atTop := by
    unfold population
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hw : Tendsto (fun n => 2 / Real.sqrt (population n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp ht)
  have he : 0 < ε / 3 := by positivity
  have hl := (S.discount_residual_uniform E.mark E.unit E.horizon _ he).add
    (S.response_of_equation E hG _ he)
  rw [zero_add] at hl
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ hl
  filter_upwards [hw.eventually_lt_const he] with n hn
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro ζ hζ
  by_contra h
  let j := NestedSampling.completed n H
  let L := sectionProjection π μ z F f (discounted f) j ζ
  let R := sectionProjection π μ z F (G 0) (sectionCurve G) j ζ
  let T := sectionReport π z F f j ζ
  let A := discountDrift μ z F f j ζ
  let B' := discountDeviation π D Q z F f j ζ
  have h₁ : |T - (L + A)| < ε / 3 := (total_discount π μ z F f j ζ E.unit).trans_lt hn
  have h₂ : |A - B'| < ε / 3 := lt_of_not_ge fun hh => h (.inl ⟨j,le_rfl,hh⟩)
  have h₃ : |L + B' - R| < ε / 3 := lt_of_not_ge fun hh => h (.inr hh)
  change ε ≤ |T - R| at hζ
  apply (not_lt.mpr hζ)
  refine (abs_sub_le _ (L + A) _).trans_lt ?_
  have hh := abs_sub_le (L + A) (L + B') R
  rw [add_sub_add_left_eq_sub] at hh
  linarith only [h₁,h₂,h₃,hh]

/-- Equation (6) in probability on the direct row, for any bounded
measurable mark and the canonical unscaled response curve. -/
theorem total_projection (hH : 0 ≤ H) (hf : Measurable f)
    (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) (ε : ℝ) (hε : 0 < ε) :
    let G := sectionBackwardCurve D Q z f H
    Tendsto (fun n => (directLaw π μ n).real {ζ |
      ε ≤ |sectionReport π z F f (NestedSampling.completed n H) ζ -
        sectionProjection π μ z F (G 0) (sectionCurve G) (NestedSampling.completed n H) ζ|})
      atTop (𝓝 0) := by
  obtain ⟨c,B,K,G,hc,E,he,_,_,_,hg⟩ := section_scaled_curve D Q S.rank hH hf hb
  refine (S.projection_of_equation E he (ε/c) (div_pos hε hc)).congr fun n => ?_
  congr 1
  ext ζ
  have hf' : (fun x => c * (f x / c)) = f := funext fun x => mul_div_cancel₀ _ hc.ne'
  have ha : sectionCurve (sectionBackwardCurve D Q z f H) =
      (fun n i x => c * sectionCurve G n i x) := by rw [hg]; rfl
  have h0 : sectionBackwardCurve D Q z f H 0 = (fun x => c * G 0 x) := by rw [hg]
  simp only [mem_ofPred_eq]
  rw [ha,h0,scale_projection,← hf',sectionReport_const_mul]
  rw [hf',← mul_sub,abs_mul,abs_of_pos hc,div_le_iff₀' hc]

end SectionRun
end ParticleReview.Growing
