module

public import ParticleAdaptiveZeroPosterior

/-! # Pathwise posterior errors without a lower bound on the sample denominator

Nonnegative weights make the numerator vanish whenever the denominator
does. Expanding the error using the fitted ratio then leaves only the
deterministic prior mean in the denominator. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling

namespace ParticleReview.AdaptiveRule

variable {d : ℕ} {M : Model d} (A : AdaptiveRule M) {f u : Point d → ℝ} {U : ℝ}

theorem markedTotal_nonneg (hf : ∀ x, 0 ≤ f x) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    0 ≤ A.markedTotal n ω k f := by
  apply add_nonneg
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (eventWeight_succ_pos n j).le (hf _)
  · exact mul_nonneg (Real.exp_pos _).le
      (div_nonneg (Finset.sum_nonneg fun _ _ => hf _) (by positivity))

theorem abs_markedTotal_mul_le (hf : ∀ x, 0 ≤ f x) (bu : ∀ x, |u x| ≤ U)
    (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    |A.markedTotal n ω k (fun x => f x * u x)| ≤ U * A.markedTotal n ω k f := by
  have hs (a : ℝ) (ha : ∀ x, 0 ≤ U + a * u x) :
      0 ≤ U * A.markedTotal n ω k f + a * A.markedTotal n ω k (fun x => f x * u x) := by
    rw [← A.markedTotal_linear_pair]
    apply A.markedTotal_nonneg
    intro x
    convert mul_nonneg (hf x) (ha x) using 1
    ring
  exact abs_le.mpr ⟨by linarith [hs 1 (fun x => by linarith [(abs_le.mp (bu x)).1])],
    by linarith [hs (-1) (fun x => by linarith [(abs_le.mp (bu x)).2])]⟩

theorem abs_zeroPosterior_le (hf : ∀ x, 0 ≤ f x) (bu : ∀ x, |u x| ≤ U)
    (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    |A.zeroPosterior f u n ω k| ≤ U := by
  rcases (A.markedTotal_nonneg hf n ω k).eq_or_lt with he | hp
  · rw [A.zeroPosterior_of_zero u he.symm, abs_zero]
    exact (abs_nonneg _).trans (bu 0)
  rw [zeroPosterior, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  exact A.abs_markedTotal_mul_le hf bu n ω k

/-- The identity holds even if the completed denominator is zero. -/
theorem zeroPosterior_mul (hf : ∀ x, 0 ≤ f x) (bu : ∀ x, |u x| ≤ U)
    (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    A.zeroPosterior f u n ω k * A.markedTotal n ω k f =
      A.markedTotal n ω k (fun x => f x * u x) := by
  by_cases he : A.markedTotal n ω k f = 0
  · have h := A.abs_markedTotal_mul_le hf bu n ω k
    rw [he, mul_zero, abs_nonpos_iff] at h
    rw [he, mul_zero, h]
  exact div_mul_cancel₀ _ he

theorem zeroPosterior_error (hf : ∀ x, 0 ≤ f x) (bu : ∀ x, |u x| ≤ U)
    (hZ : 0 < ∫ x, f x ∂M.prior) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    |A.zeroPosterior f u n ω k - (∫ x, f x * u x ∂M.prior) / (∫ x, f x ∂M.prior)| ≤
      (|A.markedTotal n ω k (fun x => f x * u x) - ∫ x, f x * u x ∂M.prior| +
        U * |A.markedTotal n ω k f - ∫ x, f x ∂M.prior|) / (∫ x, f x ∂M.prior) := by
  rw [le_div_iff₀ hZ]
  conv_lhs => rhs; rw [← abs_of_pos hZ]
  rw [← abs_mul, sub_mul, div_mul_cancel₀ _ hZ.ne']
  have he := A.zeroPosterior_mul hf bu n ω k
  rw [show A.zeroPosterior f u n ω k * (∫ x, f x ∂M.prior) - (∫ x, f x * u x ∂M.prior) =
      (A.markedTotal n ω k (fun x => f x * u x) - ∫ x, f x * u x ∂M.prior) -
      A.zeroPosterior f u n ω k * (A.markedTotal n ω k f - ∫ x, f x ∂M.prior) by
        rw [← he]; ring]
  apply (abs_sub ..).trans
  rw [abs_mul]
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (A.abs_zeroPosterior_le hf bu n ω k) (abs_nonneg _))

end ParticleReview.AdaptiveRule
