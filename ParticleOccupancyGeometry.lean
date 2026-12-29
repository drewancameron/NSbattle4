module

public import Challenge

/-! # Block lengths for filling a strict cut

After time two, split R/4 units of log-mass time into m blocks of equal
integer length. Each block has length at least N R/(8m) once N ≥ 8m, for
every R ≥ 1 on the same rows. The last theorem bounds the product of the m conditional
success factors from below. -/

@[expose] public section
noncomputable section
open Filter NestedSampling
namespace ParticleReview.Shrinking

/-- Common length of m blocks spanning R/4 units of time on row n. -/
def occupancyLength (n : ℕ) (R : ℝ) (m : ℕ) : ℕ :=
  ⌊population n * R / (4 * (m:ℝ))⌋₊

theorem occupancyLength_le (n : ℕ) {R : ℝ} (hR : 0 ≤ R) (m : ℕ) :
    (occupancyLength n R m : ℝ) ≤ population n * R / (4 * (m:ℝ)) := by
  have hN : (0:ℝ) < population n := by unfold population; positivity
  exact Nat.floor_le (by positivity)

/-- The m blocks after event ⌊2N⌋ end by event ⌊N(2+R/4)⌋, on every row. -/
theorem occupancyLength_completed (n : ℕ) {R : ℝ} (hR : 0 ≤ R) {m : ℕ} (hm : 0 < m) :
    completed n 2 + m * occupancyLength n R m ≤ completed n (2 + R/4) := by
  have hN : (0:ℝ) < population n := by unfold population; positivity
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  refine Nat.le_floor ?_
  push_cast
  have h1 : (completed n 2 : ℝ) ≤ population n * 2 := Nat.floor_le (by positivity)
  have h2 := mul_le_mul_of_nonneg_left (occupancyLength_le n hR m) hm'.le
  have h3 : (m:ℝ) * (population n * R / (4 * (m:ℝ))) = population n * (R/4) := by
    field_simp
  linarith

/-- Each block has at least half its real length once N R ≥ 8m. -/
theorem occupancyLength_lower {n m : ℕ} (hm : 0 < m) (hn : 8 * m ≤ n) {R : ℝ} (hR : 1 ≤ R) :
    population n * R / (8 * (m:ℝ)) ≤ (occupancyLength n R m : ℝ) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hN : (8:ℝ) * m ≤ population n := by
    have : ((8 * m : ℕ):ℝ) ≤ n := by exact_mod_cast hn
    push_cast at this
    unfold population
    linarith
  have h1 : population n * R / (4 * (m:ℝ)) - 1 < occupancyLength n R m :=
    Nat.sub_one_lt_floor _
  have h2 : 1 ≤ population n * R / (8 * (m:ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (le_trans (by positivity) hN) (sub_nonneg.2 hR)]
  have h3 : population n * R / (4 * (m:ℝ)) = 2 * (population n * R / (8 * (m:ℝ))) := by
    field_simp
    ring
  linarith

/-- Block lengths on all sufficiently large rows, uniformly over R ≥ 1. -/
theorem occupancy_length {m : ℕ} (hm : 0 < m) : ∀ᶠ n in atTop, ∀ R : ℝ, 1 ≤ R →
    completed n 2 + m * occupancyLength n R m ≤ completed n (2 + R/4) ∧
    population n * R / (8 * (m:ℝ)) ≤ (occupancyLength n R m : ℝ) ∧ m ≤ n+2 := by
  filter_upwards [eventually_ge_atTop (8 * m)] with n hn R hR
  exact ⟨occupancyLength_completed n (by linarith) hm, occupancyLength_lower hm hn hR, by omega⟩

/-- For all sufficiently large a, m blocks each failing with probability at most
exp(-ca/(8m)) all succeed with probability at least 1-ε. -/
theorem occupancy_success_of_le {c : ℝ} (hc : 0 < c) {m : ℕ} (hm : 0 < m) {ε : ℝ}
    (hε : 0 < ε) : ∃ a : ℝ, 0 < a ∧ ∀ a' : ℝ, a ≤ a' →
      1 - ε ≤ (1 - Real.exp (-(c * a' / (8 * (m:ℝ))))) ^ m := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have ht0 : 0 < |Real.log (m / ε)| + 1 := by positivity
  refine ⟨8 * m / c * (|Real.log (m / ε)| + 1), by positivity, fun a' ha => ?_⟩
  have hta : |Real.log (m / ε)| + 1 ≤ c * a' / (8 * (m:ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_left ha hc.le
    have h' : c * (8 * m / c * (|Real.log (m / ε)| + 1)) =
        (|Real.log (m / ε)| + 1) * (8 * m) := by
      field_simp
    linarith
  have hexp : Real.exp (-(c * a' / (8 * (m:ℝ)))) ≤ ε / m := by
    calc Real.exp (-(c * a' / (8 * (m:ℝ)))) ≤ Real.exp (-Real.log (m / ε)) := by
          apply Real.exp_le_exp.2
          have := le_abs_self (Real.log (m / ε))
          linarith
      _ = ε / m := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hle1 : Real.exp (-(c * a' / (8 * (m:ℝ)))) ≤ 1 :=
    Real.exp_le_one_iff.2 (by linarith)
  have hb := one_add_mul_le_pow (a := -Real.exp (-(c * a' / (8 * (m:ℝ)))))
    (by linarith) m
  have hme : (m:ℝ) * Real.exp (-(c * a' / (8 * (m:ℝ)))) ≤ ε := by
    have h := mul_le_mul_of_nonneg_left hexp hm'.le
    have h' : (m:ℝ) * (ε / m) = ε := by field_simp
    linarith
  rw [← sub_eq_add_neg] at hb
  linarith

theorem occupancy_success {c : ℝ} (hc : 0 < c) {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ 1 - ε ≤ (1 - Real.exp (-(c * a / (8 * (m:ℝ))))) ^ m := by
  obtain ⟨a, ha, h⟩ := occupancy_success_of_le hc hm hε
  exact ⟨a, ha, h a le_rfl⟩

end ParticleReview.Shrinking
