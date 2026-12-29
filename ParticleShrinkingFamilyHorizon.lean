module

public import Challenge

/-! # Family growth up to the tolerance-dependent horizon

With Nδ at least one, the extra logarithmic time from using N−1 possible
parents instead of N is bounded by one. This gives an explicit multiple
of the reciprocal tolerance for the family growth factor. -/

@[expose] public section
noncomputable section
open NestedSampling
namespace ParticleReview.Shrinking

theorem family_horizon (n : ℕ) {δ B : ℝ} (hb : 0 ≤ B) (hd : 0 < δ)
    (hδ : 1 ≤ δ * population n) (hsmall : δ ≤ 1) :
    Real.exp ((completed n (B - Real.log δ) : ℝ) / (n+1:ℝ)) ≤
      Real.exp (2*B+1) / δ := by
  have hN : 0 < population n := by unfold population; positivity
  have ht : 0 ≤ B - Real.log δ := sub_nonneg.mpr ((Real.log_nonpos hd.le hsmall).trans hb)
  have hl := Real.log_nonneg hδ
  rw [Real.log_mul hd.ne' hN.ne'] at hl
  have hlog : -Real.log δ ≤ population n - 1 := by
    linarith only [hl, Real.log_le_sub_one_of_pos hN]
  calc
    _ ≤ Real.exp (2*B+1 - Real.log δ) := by
      rw [Real.exp_le_exp, div_le_iff₀ (by positivity : 0 < (n+1:ℝ))]
      refine (Nat.floor_le (mul_nonneg hN.le ht)).trans ?_
      unfold population at hlog ⊢
      linarith only [hlog, mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) hb]
    _ = _ := by rw [Real.exp_sub, Real.exp_log hd]

end ParticleReview.Shrinking
