module

public import EvidenceResponse
public import EvidencePositiveEvolution
public import EvidenceResponseCovariance

/-! # G5.56–61 for bounded signed marks on the same initial and birth laws -/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace NestedSampling
open EvidenceBounds
variable {d m n : ℕ}

private theorem marked_forcing_support (M : Model d) (φ : Point d → ℝ) (t : ℝ) (x : Point d) (hx : r t ≤ M.mass x) :
    markedForcing M φ t x = 0 := by
  simp [markedForcing, cutTest, not_lt.mpr hx]

theorem backward_markedForcing_eq_positiveEvolution (M : Model d) (φ : Point d → ℝ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) :
    backward M s t (markedForcing M φ t) = positiveEvolution M s t (markedForcing M φ t) :=
  backward_eq_positiveEvolution M hs hst (marked_forcing_support M φ t)

/-- C1 (11–12), with the deterministic factor outside the evolution. -/
theorem markedResponse_eq_positiveEvolution (M : Model d) (φ : Point d → ℝ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (x : Point d) :
    markedResponse M φ s t x = r s * φ x +
      ∫ u in s..t, r u * positiveEvolution M s u (markedForcing M φ u) x := by
  unfold markedResponse
  congr 1
  apply intervalIntegral.integral_congr_Ioo_of_le hst
  intro u hu
  simp only [backward_markedForcing_eq_positiveEvolution M φ hs hu.1.le]

theorem abs_markedResponse_sub_le (M : Model d) {φ : Point d → ℝ} {B : ℝ}
    (hb : ∀ x, |φ x| ≤ B) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (x : Point d) :
    |markedResponse M φ s t x - r s * φ x| ≤ (2 * B * r s) * (t-s) := by
  rw [markedResponse_eq_positiveEvolution M φ hs hst, add_sub_cancel_left, ← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * B * r s) ?_).trans_eq
  · simp [abs_of_nonneg (sub_nonneg.mpr hst), mul_comm]
  intro u hu
  rw [uIoc_of_le hst] at hu
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < r u from Real.exp_pos _)]
  apply (mul_le_mul_of_nonneg_left
    (abs_positiveEvolution_le_exp M hu.1.le (abs_markedForcing_le M hb u) x)
    (show 0 ≤ r u from (Real.exp_pos _).le)).trans_eq
  rw [mul_left_comm, r, r, ← Real.exp_add]
  rw [show -u + (u - s) = -s by ring]

/-- A uniform response envelope, with the signed test size kept explicit. -/
theorem abs_markedResponse_le (M : Model d) {φ : Point d → ℝ} {B : ℝ}
    (hb : ∀ x, |φ x| ≤ B) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (x : Point d) :
    |markedResponse M φ s t x| ≤ B + 2 * B * t := by
  have hB := (abs_nonneg _).trans (hb x)
  have hr : r s ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)
  have h₁ : |r s * φ x| ≤ B := by
    rw [abs_mul, abs_of_pos (show 0 < r s from Real.exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hr).trans (hb x)
  have h₂ := abs_markedResponse_sub_le M hb hs hst x
  have h₃ : (2 * B * r s) * (t-s) ≤ 2 * B * t := by
    exact mul_le_mul (mul_le_of_le_one_right (by positivity) hr) (sub_le_self _ hs)
      (sub_nonneg.mpr hst) (by positivity)
  linarith [abs_sub_abs_le_abs_sub (markedResponse M φ s t x) (r s * φ x)]

/-- The initial term is present even if one horizon is zero. Birth innovations
contribute up to the earlier horizon, with both responses centered at that birth. -/
theorem markedLimitCov_eq_response (M : Model d) {φ ψ : Point d → ℝ}
    (hφ : BB φ) (hψ : BB ψ) {t v : ℝ} (ht : 0 ≤ t) (hv : 0 ≤ v) :
    markedLimitCov M t φ v ψ =
      testCov (fun h => ∫ x, h x ∂M.prior) (markedResponse M φ 0 t) (markedResponse M ψ 0 v) +
      ∫ s in Ioo 0 (min t v),
        testCov (fluidLiveMean M s) (markedResponse M φ s t) (markedResponse M ψ s v) := by
  have he {f : Point d → ℝ} (hf : BB f) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
      projectedMarkedResponse M f a b = markedResponse M f a b :=
    funext fun x => (markedResponse_eq_projected M hf ha hab x).symm
  rw [markedLimitCov_projected M hφ hψ, he hφ le_rfl ht, he hψ le_rfl hv]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  change testCov _ (projectedMarkedResponse M φ s t) (projectedMarkedResponse M ψ s v) = _
  rw [he hφ hs.1.le (hs.2.le.trans (min_le_left _ _)),
    he hψ hs.1.le (hs.2.le.trans (min_le_right _ _))]

/-- Absolute integrability of the cross-time birth covariance in G5.61. -/
theorem integrableOn_markedResponse_birthCov (M : Model d) {φ ψ : Point d → ℝ}
    (hφ : BB φ) (hψ : BB ψ) {t v : ℝ}
    (ht : 0 ≤ t) (hv : 0 ≤ v) :
    IntegrableOn (fun s => testCov (fluidLiveMean M s) (markedResponse M φ s t)
      (markedResponse M ψ s v)) (Ioo 0 (min t v)) := by
  let u (s : ℝ) := max 0 (min (min t v) s)
  have hu : Measurable u := measurable_const.max (measurable_const.min measurable_id)
  have ub (s) : u s ≤ min t v := max_le (le_min ht hv) (min_le_left _ s)
  have hu0 (s : ℝ) : 0 ≤ u s := le_max_left _ _
  have h₁ := boundedBorel_markedResponse M hφ hu hu0 (fun s => (ub s).trans (min_le_left _ _))
  have h₂ := boundedBorel_markedResponse M hψ hu hu0 (fun s => (ub s).trans (min_le_right _ _))
  have hcov := ((h₁.mul h₂).fluid M hu ub).sub ((h₁.fluid M hu ub).mul (h₂.fluid M hu ub))
  obtain ⟨C,hC⟩ := hcov.bound
  apply IntegrableOn.congr_fun (IntegrableOn.of_bound (by simp [Real.volume_Ioo])
    hcov.meas.aestronglyMeasurable C (ae_of_all _ hC)) _ measurableSet_Ioo
  intro s hs
  have he : u s = s := by simp [u, min_eq_right hs.2.le, max_eq_right hs.1.le]
  simp only [testCov, he]

theorem markedResponse_likelihood (M : Model d) :
    markedResponse M M.likelihood = evidenceResponse M := rfl

theorem markedLimitCov_likelihood (M : Model d) (F : Tests M m n) (t v : ℝ) :
    markedLimitCov M t M.likelihood v M.likelihood = limitCov M F t .evidence v .evidence := rfl

theorem markedLimitCov_zero (M : Model d) {φ ψ : Point d → ℝ} (hφ : BB φ) (hψ : BB ψ) :
    markedLimitCov M 0 φ 0 ψ = testCov (fun h => ∫ x, h x ∂M.prior) φ ψ := by
  rw [markedLimitCov_eq_response M hφ hψ le_rfl le_rfl]
  have he (f : Point d → ℝ) : markedResponse M f 0 0 = f := by
    funext x
    simp [markedResponse, r]
  simp [he]

end NestedSampling
