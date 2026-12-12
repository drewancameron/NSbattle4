module

public import Challenge
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Quadratic control of the logarithmic cutoff error (G5.49–50)

On the physical interval the reference mass is at least twice ρ. If q
falls below ρ, the squared mass deviation is at least ρ² and the unscaled
logarithm controls the remainder. The resulting bound holds across both regions.
-/

@[expose] public section
noncomputable section
open Real
namespace NestedSampling

private theorem log_remainder_nonneg {q s : ℝ} (hq : 0 < q) (hs : 0 < s) :
    0 ≤ -log q + log s + (q-s)/s := by
  have h := log_le_sub_one_of_pos (div_pos hq hs)
  rw [log_div hq.ne' hs.ne'] at h
  rw [show (q-s)/s = q/s-1 by field_simp]
  linarith

/-- The local constant in G5.49. The reference mass is at least twice
the localization threshold, and the observed cutoff is at least ρ. -/
theorem abs_neg_log_taylor_on_band {q s ρ : ℝ} (hρ : 0 < ρ) (hq : ρ ≤ q) (hs : 2*ρ ≤ s) :
    |-log q + log s + (q-s)/s| ≤ (q-s)^2 / (2*ρ^2) := by
  have hsp : 0 < s := by linarith
  have hqp := hρ.trans_le hq
  rw [abs_of_nonneg (log_remainder_nonneg hqp hsp)]
  have hlog := log_le_sub_one_of_pos (div_pos hsp hqp)
  rw [log_div hsp.ne' hqp.ne'] at hlog
  calc
    _ ≤ (s/q-1) + (q-s)/s := by linarith
    _ = (q-s)^2/(s*q) := by field_simp; ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      simpa only [pow_two,mul_assoc] using mul_le_mul hs hq hρ.le hsp.le

/-- In the small-cutoff region the discrepancy is at most the unscaled
negative log. Combining the two regions yields a bound for all q > 0. -/
theorem abs_neg_log_taylor_le {q s ρ Y : ℝ} (hq : 0 < q) (hρ : 0 < ρ)
    (hs : 2*ρ ≤ s) (hs₁ : s ≤ 1) (hY : 0 ≤ Y) (hy : -log q ≤ Y) :
    |-log q + log s + (q-s)/s| ≤ (1+Y)*(q-s)^2/ρ^2 := by
  have hsp : 0 < s := by linarith
  by_cases h : ρ ≤ q
  · apply (abs_neg_log_taylor_on_band hρ h hs).trans
    calc
      _ ≤ (q-s)^2/ρ^2 := div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hρ) (by linarith [sq_nonneg ρ])
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        nlinarith only [mul_nonneg hY (sq_nonneg (q-s))]
  · rw [abs_of_nonneg (log_remainder_nonneg hq hsp)]
    have he : (q-s)/s ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hsp.le
    have hl : log s ≤ 0 := log_nonpos hsp.le hs₁
    have hsq : ρ^2 ≤ (q-s)^2 := by
      rw [← neg_sq (q-s)]
      exact pow_le_pow_left₀ hρ.le (by linarith) 2
    apply (show -log q + log s + (q-s)/s ≤ Y by linarith).trans
    rw [le_div_iff₀ (sq_pos_of_pos hρ)]
    nlinarith only [mul_le_mul_of_nonneg_left hsq hY, sq_nonneg (q-s)]

/-- Physical scaling of the bound, with a single all-orders envelope.
R bounds the root-population mass error and Y the terminal negative log. -/
theorem scaled_clock_taylor_le {q t H Y R N : ℝ} (ht : t ∈ Set.Icc 0 H)
    (hN : 0 < N) (hq : 0 < q) (hY : 0 ≤ Y) (hy : -log q ≤ Y)
    (hR : sqrt N * |q-r t| ≤ R) :
    |sqrt N * (-log q-t) + sqrt N*(q-r t)/r t| ≤
      (1+Y+R)^3 / ((r H/2)^2 * sqrt N) := by
  let ρ := r H/2
  have hr : 0 < ρ := half_pos (exp_pos _)
  have hs : 2*ρ ≤ r t := by
    have hh : r H ≤ r t := exp_le_exp.mpr (neg_le_neg ht.2)
    dsimp only [ρ]
    linarith
  have hr₁ : r t ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr ht.1)
  have hroot := sqrt_pos.mpr hN
  have hR₀ := (mul_nonneg hroot.le (abs_nonneg _)).trans hR
  have h := abs_neg_log_taylor_le hq hr hs hr₁ hY hy
  have hfac : sqrt N * (-log q-t) + sqrt N*(q-r t)/r t =
      sqrt N * (-log q + log (r t) + (q-r t)/r t) := by rw [r, log_exp]; ring
  rw [hfac,abs_mul,abs_of_pos hroot]
  apply (mul_le_mul_of_nonneg_left h hroot.le).trans
  change sqrt N * ((1+Y)*(q-r t)^2/ρ^2) ≤ (1+Y+R)^3/(ρ^2*sqrt N)
  rw [le_div_iff₀ (mul_pos (sq_pos_of_pos hr) hroot)]
  calc
    _ = (1+Y)*(sqrt N * |q-r t|)^2 := by
      rw [mul_pow,sq_abs]
      field_simp
    _ ≤ (1+Y)*R^2 := by
      gcongr
    _ ≤ _ := by
      rw [pow_succ (1+Y+R) 2, mul_comm (1+Y)]
      exact mul_le_mul (pow_le_pow_left₀ hR₀ (by linarith) 2) (by linarith) (by linarith)
        (sq_nonneg _)

end NestedSampling
