module

public import Challenge

/-! # Logarithmic moment orders for the family bound

Each population is at least two, so log N / log 2 covers the unit
rounding error of the ceiling even on the first row.
-/

@[expose] public section
noncomputable section
open NestedSampling
namespace ParticleReview.Shrinking

theorem family_power (p : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, ∃ q : ℕ, 0 < q ∧
      (q:ℝ) ≤ A * Real.log (population n) ∧
      population n / (2:ℝ)^q ≤ 1 / Real.sqrt (population n)^p := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨((p:ℝ)+2) / Real.log 2,by positivity,fun n => ?_⟩
  let N := population n
  have hN : 0 < N := by unfold N population; positivity
  have hN2 : 2 ≤ N := by unfold N population; exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hlog := Real.log_le_log (by norm_num) hN2
  have hL := h2.trans_le hlog
  let x := ((p:ℝ)+1) * Real.log N / Real.log 2
  have hx : 0 < x := by unfold x; positivity
  have hq := Nat.le_ceil x
  refine ⟨⌈x⌉₊,Nat.cast_pos.mp (hx.trans_le hq),?_,?_⟩
  · apply (Nat.ceil_lt_add_one hx.le).le.trans
    calc
      _ ≤ x + Real.log N / Real.log 2 := add_le_add le_rfl ((one_le_div h2).mpr hlog)
      _ = ((p:ℝ)+2) / Real.log 2 * Real.log N := by unfold x; ring
  · rw [div_le_div_iff₀ (by positivity) (by unfold population; positivity),one_mul]
    calc
      N * Real.sqrt N ^ p = Real.exp (Real.log N + p * (Real.log N / 2)) := by
        rw [Real.exp_add,Real.exp_nat_mul,Real.exp_half,Real.exp_log hN]
      _ ≤ Real.exp ((⌈x⌉₊:ℝ) * Real.log 2) := by
        apply Real.exp_le_exp.mpr
        linarith only [(div_le_iff₀ h2).mp hq,mul_nonneg (Nat.cast_nonneg p) hL.le]
      _ = _ := by rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)]

end ParticleReview.Shrinking
