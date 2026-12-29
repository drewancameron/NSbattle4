module

public import ParticleRawSource
import ParticleRawBackward
import LiveIncomingCutoff

/-! # The augmented physical law as input to the adaptive live projection

The unit cut has zero variance at time zero. This pins down the anchor
of the continuous live map even when the chosen tests have repetitions.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview

variable {d m l : ℕ} {H κ : ℝ} (M : Model d) (F : Tests M m l)
    (hH : 0 ≤ H) (Q : ProbabilityMeasure (LimitPaths H (Fin ((m+1)+l))))
    (hQ : RawPhysicalEvaluations M κ (rawSourceTests M F) Q)

include hQ in
theorem rawSource_initial_one_ae :
    ∀ᵐ w ∂Q.toMeasure, w ⟨0, le_rfl, hH⟩ (Fin.natAdd (m+1) F.oneIndex) = 0 := by
  let t : ClockInterval H := ⟨0, le_rfl, hH⟩
  let j := Fin.natAdd (m+1) F.oneIndex
  have h := hQ.gaussian 1 (fun _ => t) (fun _ => j) (fun _ => 1)
  have hz : rawPhysicalCov M κ t (rawSourceTests M F j) t (rawSourceTests M F j) = 0 := by
    rw [rawSourceTests_cov]
    simp [j, t, fullSourceList, rawJointCov, projectField, recordCutCoord, evidenceTests, F.one_eq,
      cutTest_r_zero, rawXiCov, rawBackward_eq_of_le M κ (le_refl (0:ℝ)), testCov]
  simp only [Fin.sum_univ_one, one_mul, hz, Real.toNNReal_zero, gaussianReal_zero_var] at h
  have hm : Measurable (fun w : LimitPaths H (Fin ((m+1)+l)) => w t j) :=
    (measurable_pi_apply j).comp (ContinuousMap.measurable_eval t)
  apply ae_of_ae_map (μ := Q.toMeasure) (p := fun y : ℝ => y = 0) hm.aemeasurable
  rw [h.2]
  simp

include hQ in
/-- One physical input supplies the second moment, raw covariances, every
Gaussian contrast and the exact initial anchor required for G5.42. -/
theorem rawSource_input {A : AdaptiveRule M} (hA : A.RawPhysicalPathCLT κ (rawSourceTests M F) Q) :
    MemLp id 2 Q.toMeasure ∧
    (∀ s t : ClockInterval H, ∀ u v, covEntry Q.toMeasure pathValue s u t v =
      rawJointCov M κ (evidenceTests M F) s (recordCutCoord (fullSourceList m l u)) t
        (recordCutCoord (fullSourceList m l v))) ∧
    (∀ (k : ℕ) (t : Fin k → ClockInterval H) (j : Fin k → Fin ((m+1)+l)) (b : Fin k → ℝ),
      ∃ v : NNReal, Q.toMeasure.map (fun w => ∑ r, b r * w (t r) (j r)) = gaussianReal 0 v) ∧
    (∀ᵐ w ∂Q.toMeasure, w ⟨0, le_rfl, hH⟩ (Fin.natAdd (m+1) F.oneIndex) = 0) := by
  refine ⟨?_, fun s t u v => (hQ.covariance s t u v).trans (rawSourceTests_cov M F κ s u t v),
    fun k t j b => ⟨_, (hQ.gaussian k t j b).2⟩, rawSource_initial_one_ae M F hH Q hQ⟩
  have he (w : LimitPaths H (Fin ((m+1)+l))) : pathSup H (pathValue w) = ‖w‖ := by
    rw [ContinuousMap.norm_eq_iSup_norm, pathSup]
    exact iSup_congr fun u => by simp [pathValue, u.2]
  apply (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mpr
  simpa only [he, id_eq] using hA.rawMoments.finiteLimit 2

end ParticleReview
