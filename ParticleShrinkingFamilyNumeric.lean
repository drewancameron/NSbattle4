module

public import Challenge

/-! # A polynomial bound for family sizes up to c log N

The factor N/(N−1) in the growth exponent tends to one. For c < 1,
choose an intermediate exponent a < 1 and then a fixed integer moment
order q with q(1−a) > 1 + p/2.
-/

@[expose] public section
noncomputable section
open Filter Topology NestedSampling
namespace ParticleReview.Shrinking

theorem family_numeric {c ε : ℝ} (hc : 0 ≤ c) (hc1 : c < 1) (he : 0 < ε) (p : ℕ) :
    ∃ q : ℕ, 0 < q ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      population n * ((q.factorial : ℝ) * Real.exp
        ((completed n (c * Real.log (population n)) : ℝ) * q / (n+1:ℝ))) /
        (ε * population n)^q ≤ C / Real.sqrt (population n)^p := by
  obtain ⟨a,hca,ha⟩ := exists_between hc1
  have ha1 := sub_pos.mpr ha
  obtain ⟨q,hq⟩ := exists_nat_gt ((1 + (p:ℝ)/2) / (1-a))
  have hq0 : 0 < q := Nat.cast_pos.mp (lt_trans (by positivity) hq)
  have hpow : 1 + a*q + (p:ℝ)/2 ≤ q := by
    linarith only [(div_lt_iff₀ ha1).mp hq]
  refine ⟨q,hq0,(q.factorial : ℝ) / ε^q,by positivity,?_⟩
  have ht : Tendsto (fun n : ℕ => (n+1:ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop
  filter_upwards [(ht.const_div_atTop c).eventually_lt_const (sub_pos.mpr hca)] with n hn
  let N := population n
  let L := Real.log N
  let u := (completed n (c * L) : ℝ) * q / (n+1:ℝ)
  have hN : 0 < N := by unfold N population; positivity
  have hL : 0 ≤ L := Real.log_nonneg (by unfold N population; linarith [Nat.cast_nonneg (α := ℝ) n])
  have hden : 0 < (n+1:ℝ) := by positivity
  have hr : c * N / (n+1:ℝ) ≤ a := by
    rw [div_le_iff₀ hden]
    unfold N population
    linarith only [(div_lt_iff₀ hden).mp hn]
  have hu : u ≤ a * (L * q) := by
    calc
      _ ≤ N * (c * L) * q / (n+1:ℝ) := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg hN.le (mul_nonneg hc hL)))
          (Nat.cast_nonneg q)) hden.le
      _ = c * N / (n+1:ℝ) * (L * q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hr (by positivity)
  have hmain : N * Real.exp u * Real.sqrt N ^ p ≤ N ^ q := by
    calc
      _ = Real.exp (L + u + p * (L/2)) := by
        unfold L
        rw [Real.exp_add,Real.exp_add,Real.exp_nat_mul,Real.exp_half,Real.exp_log hN]
      _ ≤ Real.exp (q * L) := by
        apply Real.exp_le_exp.mpr
        linarith only [hu,mul_le_mul_of_nonneg_right hpow hL]
      _ = _ := by unfold L; rw [Real.exp_nat_mul,Real.exp_log hN]
  change N * ((q.factorial : ℝ) * Real.exp u) / (ε*N)^q ≤
    ((q.factorial : ℝ) / ε^q) / Real.sqrt N ^ p
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_pow]
  calc
    _ = (q.factorial : ℝ) * (N * Real.exp u * Real.sqrt N ^ p) := by ring
    _ ≤ (q.factorial : ℝ) * N ^ q := mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = _ := by field_simp

end ParticleReview.Shrinking
