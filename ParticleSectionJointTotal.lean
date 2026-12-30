module

public import ParticleSectionJointLift
public import ParticleSectionJointMatrix

/-! # The joint law for completed totals at a common event index

The same measured history and the same index enter every coordinate.
The scalar law for each linear combination identifies the law on the
full Euclidean space, including zero and singular covariance matrices. -/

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
    {f : Fin p → X → ℝ} {J : ∀ n, DirectNoise X Ω n → ℕ}

theorem SectionRun.joint_total (S : SectionRun π μ ν D Q z F) (hH : 0 ≤ H)
    (hf : ∀ i, Measurable (f i)) (bf : ∀ i, ∃ C : ℝ, ∀ x, |f i x| ≤ C)
    (hm : ∀ n, Measurable (J n)) (hJ : SectionConsistent π μ H J) :
    (sectionResponseMatrix π D Q z f H).PosSemidef ∧
    SectionJointGaussian π μ (fun n ζ i => sectionReport π z F (f i) (J n ζ) ζ)
      (sectionResponseMatrix π D Q z f H) := by
  have hM := S.response_psd hH hf bf
  refine ⟨hM,gaussianVector_clt_of_projections (Ω := DirectNoise X Ω) (directLaw π μ)
    (fun n ζ i => sectionReport π z F (f i) (J n ζ) ζ)
    (fun n i => (((measurable_row_total S.rank S.draw (hf i) (hm n)).sub_const _).const_mul
      _).aemeasurable) _ hM ?_⟩
  intro a
  obtain ⟨hg,bg⟩ := sectionMark_sum hf bf a
  have h := S.gaussian_total hH hg bg hm hJ
  rw [sectionResponseVariance_sum D Q S.rank S.uniform hH hf bf a] at h
  simp_rw [sectionReport_sum π z F hf bf a] at h
  exact h

theorem SectionRun.joint_deterministic (S : SectionRun π μ ν D Q z F) (hH : 0 ≤ H)
    (hf : ∀ i, Measurable (f i)) (bf : ∀ i, ∃ C : ℝ, ∀ x, |f i x| ≤ C) :
    (sectionResponseMatrix π D Q z f H).PosSemidef ∧
    SectionJointGaussian π μ
      (fun n ζ i => sectionReport π z F (f i) (NestedSampling.completed n H) ζ)
      (sectionResponseMatrix π D Q z f H) :=
  S.joint_total hH hf bf (fun _ => measurable_const) (section_deterministic π μ hH)

end ParticleReview.Growing
