module

public import ParticleSectionJointTotal
public import ParticleSectionJointCoordinate
public import ParticleSectionJointRatio

/-! # Joint totals and posterior averages

All coordinates use the same labelled path, index and score. A posterior
uses its own normalised contrast in the covariance matrix. The actual
reported ratio retains its zero-denominator fallback. -/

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

def sectionJointMatrix (π : Measure X) (D : Kernel X W) (Q : Kernel W X)
    [IsMarkovKernel D] [IsMarkovKernel Q] (z L : X → ℝ) (q : Fin p → SectionCoordinate X)
    (H : ℝ) := sectionResponseMatrix π D Q z (fun i => (q i).effective π L) H

/-- Joint convergence for a fixed finite list at any common consistent
measurable index. The index need not be a stopping time. -/
theorem SectionRun.joint_reports (S : SectionRun π μ ν D Q z F) (hH : 0 ≤ H)
    (hL : Measurable L) (bL : ∃ C : ℝ, ∀ x, |L x| ≤ C) (hp : 0 < ∫ x, L x ∂π)
    (q : Fin p → SectionCoordinate X) {J : ∀ n, DirectNoise X Ω n → ℕ}
    (hm : ∀ n, Measurable (J n)) (hJ : SectionConsistent π μ H J) :
    (sectionJointMatrix π D Q z L q H).PosSemidef ∧
    SectionJointGaussian π μ
      (fun n ζ i => (q i).value π z L (J n ζ) (directHistory z F n ζ))
      (sectionJointMatrix π D Q z L q H) := by
  have hf i := (q i).measurable_effective π hL
  have bf i := (q i).bounded_effective π bL
  obtain ⟨hM,h⟩ := S.joint_total hH hf bf hm hJ
  refine ⟨hM,h.perturb
    (fun n i => ((measurable_row_total S.rank S.draw (hf i) (hm n)).sub_const _).const_mul _)
    (fun n i => (q i).measurable_direct π S.rank S.draw hL (hm n)) ?_⟩
  intro i ε he
  cases q i with
  | total f _ _ =>
    simp only [SectionCoordinate.value,SectionCoordinate.effective,sectionReport,sub_self,
      abs_zero,not_le.mpr he,Set.ofPred_false,measure_empty]
    exact tendsto_const_nhds
  | posterior u hu bu => exact S.posterior_linearize hH hL bL hu bu hp hm hJ ε he

/-- Read the same finite vector after the first strict hit or a deadline.
Both searches retain the completed live remainder. -/
theorem SectionStop.joint_reports (stop : SectionStop π μ z F L δ H)
    (S : SectionRun π μ ν D Q z F) (q : Fin p → SectionCoordinate X) :
    let M := sectionJointMatrix π D Q z L q H
    let law := fun J : ∀ n, History X n → ℕ =>
      SectionJointGaussian π μ (fun n ζ i => (q i).value π z L
        (J n (directHistory z F n ζ)) (directHistory z F n ζ)) M
    M.PosSemidef ∧ law (History.index z L δ) ∧
    ∀ b : ℕ → ℝ, (∃ t > H, ∀ᶠ n in atTop, t ≤ b n) →
      law (fun n => History.deadline z L δ (b n) n) := by
  have h := S.joint_reports stop.stop.positive.le stop.score stop.bounded stop.positive q
    (measurable_row_index S.rank S.draw stop.score δ) stop.uncapped
  exact ⟨h.1,h.2,fun b hb =>
    (S.joint_reports stop.stop.positive.le stop.score stop.bounded stop.positive q
      (fun n => measurable_row_deadline S.rank S.draw stop.score δ (b n) n)
      (stop.capped b hb)).2⟩

end ParticleReview.Growing
