module

public import ParticleSectionMaxShell

/-!
# A scalar discrete weighted Gronwall lemma

`section_recursion` closes a triangular recursion in which the bound at depth `d` and
step `j` uses the earlier steps at depths `d + 1` and `1`.  The weight `d + 1` is
preserved because `(d + 2) + 2 + 1 ≤ 5 (d + 1)`.
-/

@[expose] public section

namespace ParticleReview.Growing

/-- Discrete weighted Gronwall bound for the section recursion. -/
theorem section_recursion {N C R : ℝ} {k : ℕ} (hN : 0 < N) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (E : ℕ → ℕ → ℝ)
    (h : ∀ j d : ℕ, j + d ≤ k → E j d ≤ (d+1 : ℝ)*R +
      ∑ i ∈ Finset.range j, C / N * (E i (d+1) + E i 1 + R))
    (j d : ℕ) (hjk : j+d ≤ k) :
    E j d ≤ (d+1 : ℝ)*R * Real.exp (5*C*j/N) := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 5 * C / N := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have ha : (1 : ℝ) ≤ 1 + x := by linarith
  have geom : ∀ m : ℕ, ∑ i ∈ Finset.range m, x * (1 + x) ^ i = (1 + x) ^ m - 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  have key : ∀ j d : ℕ, j + d ≤ k → E j d ≤ (d+1 : ℝ) * R * (1 + x) ^ j := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro d hjd
      have hsum : ∑ i ∈ Finset.range j, C / N * (E i (d+1) + E i 1 + R)
          ≤ ∑ i ∈ Finset.range j, ((d+1 : ℝ) * R) * (x * (1 + x) ^ i) := by
        apply Finset.sum_le_sum
        intro i hi
        have hij : i < j := Finset.mem_range.mp hi
        have h1 := ih i hij (d+1) (by omega)
        have h2 := ih i hij 1 (by omega)
        have hp : (1 : ℝ) ≤ (1 + x) ^ i := one_le_pow₀ ha
        have hCN : 0 ≤ C / N := by positivity
        have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        have hRp : 0 ≤ R * (1 + x) ^ i := by positivity
        have h3 : R ≤ R * (1 + x) ^ i := le_mul_of_one_le_right hR hp
        have hb : E i (d+1) + E i 1 + R ≤ (5 * ((d : ℝ) + 1)) * (R * (1 + x) ^ i) := by
          push_cast at h1 h2
          nlinarith [mul_nonneg hd hRp]
        calc C / N * (E i (d+1) + E i 1 + R)
            ≤ C / N * ((5 * ((d : ℝ) + 1)) * (R * (1 + x) ^ i)) :=
              mul_le_mul_of_nonneg_left hb hCN
          _ = ((d+1 : ℝ) * R) * (x * (1 + x) ^ i) := by rw [hx]; ring
      have hj := h j d hjd
      have hg : ∑ i ∈ Finset.range j, ((d+1 : ℝ) * R) * (x * (1 + x) ^ i)
          = (d+1 : ℝ) * R * ((1 + x) ^ j - 1) := by
        rw [← Finset.mul_sum, geom]
      rw [hg] at hsum
      calc E j d ≤ (d+1 : ℝ) * R + (d+1 : ℝ) * R * ((1 + x) ^ j - 1) := by linarith
        _ = (d+1 : ℝ) * R * (1 + x) ^ j := by ring
  have hexp : (1 + x) ^ j ≤ Real.exp (5*C*j/N) := by
    have hrw : 5*C*j/N = (j : ℝ) * x := by rw [hx]; ring
    rw [hrw, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) j
  calc E j d ≤ (d+1 : ℝ) * R * (1 + x) ^ j := key j d hjk
    _ ≤ (d+1 : ℝ) * R * Real.exp (5*C*j/N) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)

end ParticleReview.Growing
