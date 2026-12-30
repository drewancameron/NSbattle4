module

public import Challenge
import Mathlib.Tactic

/-! # A fourth moment bound for a ratio with a growing deadline

The initial mean I gives a lower bound I / N^d on the realised
denominator. When that denominator is small, the scaled deviation
from its positive target absorbs the population power.
-/

@[expose] public section
noncomputable section
open NestedSampling

namespace ParticleReview.Intrinsic

private theorem product_three (u v w : ℝ) :
    u * v * w ≤ u^4 + v^4 + w^2 := by
  have h : (u*v)^2 ≤ u^4 + v^4 := by
    nlinarith [sq_nonneg (u^2-v^2),sq_nonneg (u*v)]
  nlinarith [sq_nonneg (u*v-w),sq_nonneg w]

private theorem scale_deviation {Z D : ℝ} (hZ : 0 < Z) (hD : D < Z/2)
    (n d : ℕ) :
    population n ^ d ≤ (2/Z)^(2*d) * |Real.sqrt (population n) * (D-Z)|^(2*d) := by
  have hn : 0 < population n := by unfold population; positivity
  have hr : Real.sqrt (population n) ≤ 2/Z * |Real.sqrt (population n) * (D-Z)| := by
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ = 2/Z * (Real.sqrt (population n) * (Z/2)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (by linarith [neg_le_abs (D-Z)]) (Real.sqrt_nonneg _)) (by positivity)
  have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) hr (2*d)
  rw [mul_pow,pow_mul,Real.sq_sqrt hn.le] at hh
  exact hh

theorem inverse_product {Z : ℝ} (hZ : 0 < Z) (d : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) (X D I : ℝ), 0 < I → I ≤ population n ^ d * D →
      |X * D⁻¹| ^ 4 ≤ K * (1 + |X| ^ 16 +
        |Real.sqrt (population n) * (D-Z)| ^ (32*d) + (I⁻¹)^8) := by
  let C := 2/Z
  have hc : 0 < C := by unfold C; positivity
  let K := max (C^4) ((C^(2*d))^4)
  have hk : 0 ≤ K := by unfold K; positivity
  refine ⟨K,hk,fun n X D I hi hb => ?_⟩
  have hn : 0 < population n := by unfold population; positivity
  have hd : 0 < D := pos_of_mul_pos_right (hi.trans_le hb) (by positivity)
  let Y := |Real.sqrt (population n) * (D-Z)|
  have hy : 0 ≤ Y := abs_nonneg _
  rw [abs_mul,abs_of_pos (inv_pos.mpr hd)]
  rcases le_or_gt (Z/2) D with h|h
  · have hv : D⁻¹ ≤ C := (inv_anti₀ (by positivity) h).trans_eq (by unfold C; field_simp)
    have hx : |X|^4 ≤ 1 + |X|^16 := by
      rcases le_total |X| 1 with hx|hx
      · exact (pow_le_one₀ (abs_nonneg X) hx).trans (le_add_of_nonneg_right (by positivity))
      exact (pow_le_pow_right₀ hx (by decide : 4 ≤ 16)).trans (le_add_of_nonneg_left zero_le_one)
    rw [mul_pow,mul_comm]
    exact mul_le_mul ((pow_le_pow_left₀ (inv_pos.mpr hd).le hv 4).trans (le_max_left _ _))
      (hx.trans ((le_add_of_nonneg_right (pow_nonneg hy (32*d))).trans
        (le_add_of_nonneg_right (by positivity)))) (by positivity) hk
  have hv : D⁻¹ ≤ population n ^ d * I⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ hi,inv_mul_le_iff₀ hd,mul_comm D]
    exact hb
  have hu : |X| * D⁻¹ ≤ C^(2*d) * (|X| * Y^(2*d) * I⁻¹) := by
    calc
      _ ≤ |X| * ((C^(2*d) * Y^(2*d)) * I⁻¹) :=
        mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_right
          (scale_deviation hZ h n d) (by positivity))) (abs_nonneg _)
      _ = _ := by ring
  refine (pow_le_pow_left₀ (by positivity) hu 4).trans ?_
  rw [mul_pow]
  refine mul_le_mul (le_max_right _ _) ?_ (by positivity) hk
  rw [mul_pow,mul_pow,← pow_mul]
  have hh := product_three (|X|^4) ((Y^(2*d))^4) ((I⁻¹)^4)
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_mul,
    show 2*d*4*4 = 32*d by ring] at hh
  exact hh.trans (by change _ ≤ 1 + |X|^16 + Y^(32*d) + (I⁻¹)^8; norm_num)

end ParticleReview.Intrinsic
