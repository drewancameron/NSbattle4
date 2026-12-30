module

public import ParticleSectionReduction
public import ParticleSectionScaling
public import ParticleSectionDenominator
public import ParticleSectionRatio

/-! # Scaled bounded marks and the original posterior at a strict search

A deterministic contrast limit is sufficient. The denominator needs
only the existing consistency estimate, on the very same direct noise.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Topology
namespace ParticleReview.Growing
open Pool Location

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z f L u : X → ℝ} {F : ℝ → X → Ω → X} {H C c δ V : ℝ}
    {J : ∀ n, DirectNoise X Ω n → ℕ}

theorem SectionRun.scaled (S : SectionRun π μ ν D Q z F)
    (hH : 0 ≤ H) (hf : Measurable f) (hc : 0 < c) (hb : ∀ x, |f x| ≤ c)
    (G : ℝ → X → ℝ) (hg : ∀ t, Measurable (G t)) (bg : ∀ t x, |G t x| ≤ 1)
    (hC : 0 ≤ C) (hg' : ∀ s t : ℝ, ∀ x, |G s x - G t x| ≤ C * |s-t|)
    (hr : SectionResponse π μ D Q z F (fun x => f x / c) G
      (fun n _ => NestedSampling.completed n H))
    (hm : ∀ n, Measurable (J n)) (hJ : SectionConsistent π μ H J) :
    SectionGaussian π μ (fun n ζ => sectionReport π z F f (J n ζ) ζ)
      (c^2 * (variance (G 0) π + curveVariance π z H G)) := by
  have hn (x) : |f x / c| ≤ 1 := by
    rw [abs_div, abs_of_pos hc]
    exact (div_le_one hc).mpr (hb x)
  exact (S.reduce hH (hf.div_const c) hn G hg bg hC hg' hr hm hJ).of_div hc

theorem SectionRun.posterior_index (S : SectionRun π μ ν D Q z F)
    (hL : Measurable L) (bL : ∃ B : ℝ, ∀ x, |L x| ≤ B)
    (hu : Measurable u) (bu : ∃ U : ℝ, ∀ x, |u x| ≤ U) (hp : 0 < ∫ x, L x ∂π)
    (hm : ∀ n, Measurable (J n)) (hJ : SectionConsistent π μ H J)
    (hc : SectionGaussian π μ
      (fun n ζ => sectionReport π z F (sectionContrast π L u) (J n ζ) ζ) V) :
    SectionGaussian π μ (fun n ζ => sectionPosteriorReport π z F L u (J n ζ) ζ)
      (V / (∫ x, L x ∂π)^2) :=
  section_ratio S.rank S.draw hL bL hu bu hp J hm (S.denominator hL bL J hJ) hc

/-- A single deterministic law for a scaled contrast gives both searches.
The normalising constant is arbitrary subject to the displayed bound. -/
theorem SectionStop.posterior_limits (stop : SectionStop π μ z F L δ H)
    (S : SectionRun π μ ν D Q z F)
    (hu : Measurable u) (bu : ∃ U : ℝ, ∀ x, |u x| ≤ U)
    (hc : 0 < c) (hb : ∀ x, |sectionContrast π L u x| ≤ c)
    (hd : SectionGaussian π μ (fun n ζ => sectionReport π z F
      (fun x => sectionContrast π L u x / c) (NestedSampling.completed n H) ζ) V) :
    let v := c^2 * V / (∫ x, L x ∂π)^2
    SectionGaussian π μ (fun n ζ => sectionPosteriorReport π z F L u
      (History.index z L δ n (directHistory z F n ζ)) ζ) v ∧
    ∀ b : ℕ → ℝ, (∃ t > H, ∀ᶠ n in atTop, t ≤ b n) →
      SectionGaussian π μ (fun n ζ => sectionPosteriorReport π z F L u
        (History.deadline z L δ (b n) n (directHistory z F n ζ)) ζ) v := by
  have hm : Measurable (sectionContrast π L u) :=
    stop.score.mul (hu.sub_const _)
  have hn (x) : |sectionContrast π L u x / c| ≤ 1 := by
    rw [abs_div, abs_of_pos hc]
    exact (div_le_one hc).mpr (hb x)
  obtain ⟨h₁,h₂⟩ := stop.total_limits S (hm.div_const c) hn hd
  exact ⟨S.posterior_index stop.score stop.bounded hu bu stop.positive
    (measurable_row_index S.rank S.draw stop.score δ) stop.uncapped (h₁.of_div hc),
    fun b hb' => S.posterior_index stop.score stop.bounded hu bu stop.positive
      (fun n => measurable_row_deadline S.rank S.draw stop.score δ (b n) n)
      (stop.capped b hb') ((h₂ b hb').of_div hc)⟩

end ParticleReview.Growing
