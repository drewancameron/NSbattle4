module

public import ParticleSectionMeanSquareReports

/-! # Mean-square comparison and actual moments at a strict search

Reading past the fluid crossing by any fixed positive margin makes an
uncapped search and its finite deadline agree except on an event of
probability o(1/N). The limits use the original unscaled observations. -/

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
    {J : ∀ n, DirectNoise X Ω n → ℕ}

theorem SectionRun.coordinate_projection (S : SectionRun π μ ν D Q z F)
    (hH : 0 ≤ H) (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x)
    (bL : ∃ C : ℝ, ∀ x, |L x| ≤ C) (hp : 0 < ∫ x, L x ∂π)
    (q : SectionCoordinate X) (hm : ∀ n, Measurable (J n)) (hJ : SectionFast π μ H J) :
    let G := sectionBackwardCurve D Q z (q.effective π L) H
    Tendsto (fun n => ∫ ζ, (q.value π z L (J n ζ) (directHistory z F n ζ) -
      sectionProjection π μ z F (G 0) (sectionCurve G) (NestedSampling.completed n H) ζ)^2
        ∂directLaw π μ n) atTop (𝓝 0) := by
  have hf := q.measurable_effective π hL
  have bf := q.bounded_effective π bL
  have hi := (S.backward_second hH hf bf).1
  exact section_square_chain (fun n => q.value_memLp S hL h0 (hm n))
    (fun n => S.report_memLp hf bf n (NestedSampling.completed n H)) (fun n => (hi n).1)
    (S.coordinate_L2 hH hL h0 bL hp q hm hJ) (S.total_projection_L2 hH hf bf).2

theorem SectionRun.total_moments (S : SectionRun π μ ν D Q z F) (hH : 0 ≤ H)
    {f g : X → ℝ} (hf : Measurable f) (bf : ∃ C : ℝ, ∀ x, |f x| ≤ C)
    (hg : Measurable g) (bg : ∃ C : ℝ, ∀ x, |g x| ≤ C)
    (hm : ∀ n, Measurable (J n)) (hJ : SectionFast π μ H J) :
    SectionMoments (directLaw π μ)
      (fun n ζ => History.total z f n (J n ζ) (directHistory z F n ζ))
      (fun n ζ => History.total z g n (J n ζ) (directHistory z F n ζ))
      (∫ x, f x ∂π) (sectionResponseCov π D Q z f g H) :=
  S.joint_moments hH (L := fun _ => 1) measurable_const (fun _ => zero_le_one)
    ⟨1,fun _ => (abs_one).le⟩ (by simp) (.total f hf bf) (.total g hg bg) hm hJ

theorem SectionStop.joint_moments (stop : SectionStop π μ z F L δ H)
    (S : SectionRun π μ ν D Q z F) (h0 : ∀ x, 0 ≤ L x) (q r : SectionCoordinate X) :
    let C := sectionResponseCov π D Q z (q.effective π L) (r.effective π L) H
    let law := fun J : ∀ n, History X n → ℕ =>
      SectionMoments (directLaw π μ)
        (fun n ζ => let P := directHistory z F n ζ; q.statistic z L (J n P) P)
        (fun n ζ => let P := directHistory z F n ζ; r.statistic z L (J n P) P)
        (q.centre π L) C
    law (History.index z L δ) ∧
    ∀ b : ℕ → ℝ, (∃ t > H, ∀ᶠ n in atTop, t ≤ b n) →
      law (fun n => History.deadline z L δ (b n) n) :=
  ⟨S.joint_moments stop.stop.positive.le stop.score h0 stop.bounded stop.positive q r
    (measurable_row_index S.rank S.draw stop.score δ) stop.fast,
   fun b hb => S.joint_moments stop.stop.positive.le stop.score h0 stop.bounded stop.positive q r
    (fun n => measurable_row_deadline S.rank S.draw stop.score δ (b n) n)
    (stop.fast_deadline b hb)⟩

end ParticleReview.Growing
