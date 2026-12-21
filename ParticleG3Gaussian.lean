module

public import ParticleResponseTime
public import MarkedResponse
public import RefreshBackwardGaussian

/-! # G3. Identification with the original two-time marked covariance

For the Gaussian schedule the total response agrees with the physical
marked response, including its initial argument and every birth argument
up to the earlier terminal time.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview
variable {d : ℕ}

/-- The scheduled G3 response recovers the G5.61 integrand for each mark. -/
theorem totalCurve_gaussian (M : Model d) {s t : ℝ} {g : Point d → ℝ}
    (hst : s ≤ t) (hg : EvidenceBounds.BB g) :
    totalCurve (.gaussian M) t g s = markedResponse M g s t := by
  obtain ⟨C,bg⟩ := hg.bound
  have he (v : ℝ) : totalForcing (.gaussian M) g v = markedForcing M g v := by
    rw [totalForcing, RefreshSchedule.gaussian_moves,
      refreshProduct_gaussian_eq_replacementTest M _ _ hg.meas bg]
    rfl
  funext x
  rw [totalCurve_eq _ hst, markedResponse, intervalIntegral.integral_of_le hst,
    integral_Ioc_eq_integral_Ioo]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro v _
  dsimp only
  rw [totalIntegrand, RefreshSchedule.gaussian_moves, refreshBackward_gaussian_eq_backward
    M s v _ (measurable_totalForcing_at (.gaussian M) hg.meas v)
      (abs_totalForcing_le (.gaussian M) bg v), he]

theorem g3Gaussian_target (M : Model d) {t u : ℝ} {f g : Point d → ℝ}
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hf : EvidenceBounds.BB f) (hg : EvidenceBounds.BB g) :
    generalDrivingCov M t (totalCurve (.gaussian M) t f 0) (totalCurve (.gaussian M) t f)
      u (totalCurve (.gaussian M) u g 0) (totalCurve (.gaussian M) u g) =
        markedLimitCov M t f u g := by
  rw [markedLimitCov_eq_response M hf hg ht hu, generalDrivingCov,
    totalCurve_gaussian M ht hf, totalCurve_gaussian M hu hg]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  dsimp only
  rw [totalCurve_gaussian M (hs.2.le.trans (min_le_left ..)) hf,
    totalCurve_gaussian M (hs.2.le.trans (min_le_right ..)) hg]

end ParticleReview
