module

public import ParticleSectionResponse

/-! # Marginal limits for the original reports at the two strict searches

The likelihood and observable are read at the same index. The variance
of the unnormalised contrast is divided by the squared mean score. -/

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

variable {L u : X → ℝ} {δ : ℝ}

def sectionPosteriorVariance (π : Measure X) (D : Kernel X W) (Q : Kernel W X)
    [IsMarkovKernel D] [IsMarkovKernel Q] (z L u : X → ℝ) (H : ℝ) :=
  sectionResponseVariance π D Q z (sectionContrast π L u) H / (∫ x, L x ∂π)^2

theorem SectionRun.gaussian_posterior (S : SectionRun π μ ν D Q z F)
    (hH : 0 ≤ H) (hL : Measurable L) (bL : ∃ C : ℝ, ∀ x, |L x| ≤ C)
    (hu : Measurable u) (bu : ∃ C : ℝ, ∀ x, |u x| ≤ C) (hp : 0 < ∫ x, L x ∂π)
    {J : ∀ n, DirectNoise X Ω n → ℕ} (hm : ∀ n, Measurable (J n))
    (hJ : SectionConsistent π μ H J) :
    SectionGaussian π μ (fun n ζ => sectionPosteriorReport π z F L u (J n ζ) ζ)
      (sectionPosteriorVariance π D Q z L u H) := by
  have hmeas : Measurable (sectionContrast π L u) := hL.mul (hu.sub_const _)
  refine S.posterior_index hL bL hu bu hp hm hJ (S.gaussian_total hH hmeas ?_ hm hJ)
  obtain ⟨A,hA⟩ := bL
  obtain ⟨C,hC⟩ := bu
  refine ⟨A * (C + |sectionPosteriorMean π L u|),fun x => ?_⟩
  rw [sectionContrast,abs_mul]
  exact mul_le_mul (hA x) ((abs_sub ..).trans (add_le_add (hC x) le_rfl))
    (abs_nonneg _) ((abs_nonneg _).trans (hA x))

theorem SectionStop.gaussian_total (stop : SectionStop π μ z F L δ H)
    (S : SectionRun π μ ν D Q z F) (hf : Measurable f) (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    let V := sectionResponseVariance π D Q z f H
    SectionGaussian π μ (fun n ζ => sectionReport π z F f
      (History.index z L δ n (directHistory z F n ζ)) ζ) V ∧
    ∀ b : ℕ → ℝ, (∃ t > H, ∀ᶠ n in atTop, t ≤ b n) →
      SectionGaussian π μ (fun n ζ => sectionReport π z F f
        (History.deadline z L δ (b n) n (directHistory z F n ζ)) ζ) V :=
  ⟨S.gaussian_total stop.stop.positive.le hf hb
    (measurable_row_index S.rank S.draw stop.score δ) stop.uncapped,
   fun b hb' => S.gaussian_total stop.stop.positive.le hf hb
    (fun n => measurable_row_deadline S.rank S.draw stop.score δ (b n) n) (stop.capped b hb')⟩

theorem SectionStop.gaussian_posterior (stop : SectionStop π μ z F L δ H)
    (S : SectionRun π μ ν D Q z F) (hu : Measurable u) (bu : ∃ C : ℝ, ∀ x, |u x| ≤ C) :
    let V := sectionPosteriorVariance π D Q z L u H
    SectionGaussian π μ (fun n ζ => sectionPosteriorReport π z F L u
      (History.index z L δ n (directHistory z F n ζ)) ζ) V ∧
    ∀ b : ℕ → ℝ, (∃ t > H, ∀ᶠ n in atTop, t ≤ b n) →
      SectionGaussian π μ (fun n ζ => sectionPosteriorReport π z F L u
        (History.deadline z L δ (b n) n (directHistory z F n ζ)) ζ) V :=
  ⟨S.gaussian_posterior stop.stop.positive.le stop.score stop.bounded hu bu stop.positive
    (measurable_row_index S.rank S.draw stop.score δ) stop.uncapped,
   fun b hb => S.gaussian_posterior stop.stop.positive.le stop.score stop.bounded hu bu stop.positive
    (fun n => measurable_row_deadline S.rank S.draw stop.score δ (b n) n) (stop.capped b hb)⟩

end ParticleReview.Growing
