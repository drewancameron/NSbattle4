module

public import ParticleSectionJointReports

/-! # Covariance checks for the joint response

The cross term can be recovered from the variance of the sum. A posterior
diagonal agrees with the marginal variance of the normalised contrast.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Growing

variable {X W : Type} [MeasurableSpace X] [MeasurableSpace W]

theorem sectionResponseVariance_add (D : Kernel X W) (Q : Kernel W X)
    [IsMarkovKernel D] [IsMarkovKernel Q] {π : Measure X} [IsProbabilityMeasure π]
    {z f g : X → ℝ} {H : ℝ} (hz : Measurable z) (hu : π.map z = unitDraw) (hH : 0 ≤ H)
    (hf : Measurable f) (bf : ∃ C : ℝ, ∀ x, |f x| ≤ C)
    (hg : Measurable g) (bg : ∃ C : ℝ, ∀ x, |g x| ≤ C) :
    sectionResponseVariance π D Q z (fun x => f x + g x) H =
      sectionResponseVariance π D Q z f H + sectionResponseVariance π D Q z g H +
      2 * sectionResponseCov π D Q z f g H := by
  let F (i : Fin 2) := if i = 0 then f else g
  have hm (i) : Measurable (F i) := by unfold F; split <;> assumption
  have hb (i) : ∃ C : ℝ, ∀ x, |F i x| ≤ C := by unfold F; split <;> assumption
  have h := sectionResponseVariance_sum D Q hz hu hH hm hb (fun _ => 1)
  have hsym : sectionResponseCov π D Q z g f H = sectionResponseCov π D Q z f g H :=
    sectionCurveCov_comm π z H _ _
  simp [Fin.sum_univ_two,sectionResponseMatrix,F] at h
  rw [h,hsym,sectionResponseCov_self π D Q hz hH hf bf,sectionResponseCov_self π D Q hz hH hg bg]
  ring

theorem sectionResponseCov_posterior (π : Measure X) (D : Kernel X W) (Q : Kernel W X)
    [IsMarkovKernel D] [IsMarkovKernel Q] {z L u : X → ℝ} {H : ℝ}
    (hz : Measurable z) (hH : 0 ≤ H)
    (hL : Measurable L) (bL : ∃ C : ℝ, ∀ x, |L x| ≤ C)
    (hu : Measurable u) (bu : ∃ C : ℝ, ∀ x, |u x| ≤ C) :
    let c := (SectionCoordinate.posterior u hu bu).effective π L
    sectionResponseCov π D Q z c c H = sectionPosteriorVariance π D Q z L u H := by
  let q := SectionCoordinate.posterior u hu bu
  have hm : Measurable (sectionContrast π L u) := hL.mul (hu.sub_const _)
  have hb : ∃ C : ℝ, ∀ x, |sectionContrast π L u x| ≤ C := by
    obtain ⟨A,hA⟩ := bL
    obtain ⟨B,hB⟩ := bu
    refine ⟨A * (B + |sectionPosteriorMean π L u|),fun x => ?_⟩
    rw [sectionContrast,abs_mul]
    exact mul_le_mul (hA x) ((abs_sub ..).trans (add_le_add (hB x) le_rfl))
      (abs_nonneg _) ((abs_nonneg _).trans (hA x))
  refine (sectionResponseCov_self π D Q hz hH (q.measurable_effective π hL)
    (q.bounded_effective π bL)).trans ?_
  simp only [q,SectionCoordinate.effective,sectionPosteriorVariance,
    sectionResponseVariance_mul π D Q hz hH hm hb,inv_pow,div_eq_inv_mul]

end ParticleReview.Growing
