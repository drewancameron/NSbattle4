module

public import ParticleSectionResponseTail
public import ParticleSectionResponseIntegral
public import ParticleSectionResponseTransfer
public import ParticleSectionResponseScale
public import ParticleSectionResponseCurve
public import ParticleSectionPosterior

/-! # Deterministic response and the original completed total

For every bounded measurable mark the curve depends only on the section
kernels, the rank, the mark and the horizon. The initial variance uses
time zero. Birth j+1 uses the right endpoint (j+1)/N. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set Filter Topology
open Real (exp sqrt)
namespace ParticleReview.Growing
open Pool Location

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z f : X → ℝ} {F : ℝ → X → Ω → X} {B : ℝ → X → ℝ} {H K s : ℝ} {n j : ℕ}

namespace SectionRun
variable (S : SectionRun π μ ν D Q z F)
include S

/-- The record comparison for any solution in the common unit scaling. -/
theorem response_of_equation (E : SectionEquation D Q z f B H K) {G : ℝ → X → ℝ}
    (hG : ∀ s ∈ Icc 0 H, ∀ x, G s x = exp (-s) * f x + sectionPrimitive B H s x) :
    SectionResponse π μ D Q z F f G (fun n _ => NestedSampling.completed n H) :=
  S.response_transfer E hG (S.responseStep_bound E) (S.response_integral E (S.response_tail E))

/-- The deterministic-horizon approximation on the direct noise, at the
original scale of the input mark. No regularity of a shell mean is required. -/
theorem deterministic_response (hH : 0 ≤ H) (hf : Measurable f)
    (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    SectionResponse π μ D Q z F f (sectionBackwardCurve D Q z f H)
      (fun n _ => NestedSampling.completed n H) := by
  obtain ⟨c,B,K,G,hc,E,he,_,_,_,hg⟩ := section_scaled_curve D Q S.rank hH hf hb
  have h := (S.response_of_equation E he).const_mul hc
  rwa [show (fun x => c * (f x / c)) = f from funext fun x => mul_div_cancel₀ _ hc.ne',
    ← hg] at h

theorem response_variance_nonneg (hH : 0 ≤ H) (hf : Measurable f)
    (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    0 ≤ sectionResponseVariance π D Q z f H := by
  obtain ⟨c,B,K,G,hc,E,he,hm,hu,hl,hg⟩ := section_scaled_curve D Q S.rank hH hf hb
  simp only [sectionResponseVariance,hg,section_variance_scale]
  exact mul_nonneg (sq_nonneg _) (add_nonneg (variance_nonneg _ _)
    (curveVariance_nonneg S.rank S.uniform hm hu hH))

/-- One variance for the deterministic horizon and every consistent
measurable choice of index. The report includes the live remainder. -/
theorem gaussian_total (hH : 0 ≤ H) (hf : Measurable f)
    (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) {J : ∀ n, DirectNoise X Ω n → ℕ}
    (hm : ∀ n, Measurable (J n)) (hJ : SectionConsistent π μ H J) :
    SectionGaussian π μ (fun n ζ => sectionReport π z F f (J n ζ) ζ)
      (sectionResponseVariance π D Q z f H) := by
  obtain ⟨c,B,K,G,hc,E,he,hg,bg,hl,heq⟩ := section_scaled_curve D Q S.rank hH hf hb
  have hk := E.nonneg
  have h := S.reduce hH E.mark E.unit G hg bg (by positivity : 0 ≤ 1+K) hl
    (S.response_of_equation E he) hm hJ
  simp only [sectionResponseVariance,heq,section_variance_scale]
  exact h.of_div hc

theorem gaussian_deterministic (hH : 0 ≤ H) (hf : Measurable f)
    (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    SectionGaussian π μ (fun n ζ => sectionReport π z F f (NestedSampling.completed n H) ζ)
      (sectionResponseVariance π D Q z f H) :=
  S.gaussian_total hH hf hb (fun _ => measurable_const) (section_deterministic π μ hH)

end SectionRun
end ParticleReview.Growing
