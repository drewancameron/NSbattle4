module

public import ParticleSectionLevel
public import ParticleSectionSeries
public import ParticleSectionDyadic

/-! # Root-population budgets for the dyadic chain and rank mesh

Both constants are uniform in the population and excess parameter.
The depth of a word enters only through the factor d+1.
-/

@[expose] public section
noncomputable section
open NestedSampling
namespace ParticleReview.Growing

theorem chainBudget_exists {H : ℝ} (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n d : ℕ) (v : ℝ), 0 ≤ v →
      (∑ l ∈ Finset.range (dyadicDepth n + 2), 2 * chainLevel n d l H v) ≤
        (d+1:ℝ) * (C * (1+v) * Real.sqrt (population n)) := by
  obtain ⟨K,hK,hlog⟩ := chainLogBound
  have he := Real.one_le_exp (show 0 ≤ 8*H by positivity)
  refine ⟨200 * Real.exp (8*H) * (64+K), by positivity, fun n d v hv => ?_⟩
  let m := dyadicDepth n + 2
  let B := 200 * Real.exp (8*H) * (d+1:ℝ) * (1+v)
  let r := Real.sqrt (population n)
  have hB : 0 ≤ B := by unfold B; positivity
  calc
    _ = B * (r * (∑ l ∈ Finset.range m, (l+1:ℝ) * (7/8:ℝ)^l) +
          ∑ l ∈ Finset.range m, (l+1:ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      unfold B r chainLevel
      ring
    _ ≤ B * (r * 64 + K * r) := mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (chainSeries m) (Real.sqrt_nonneg _))
      (hlog n (dyadicDepth n) (dyadicDepth_le n))) hB
    _ = _ := by unfold B r; ring

theorem meshBudget_exists {H : ℝ} (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (v : ℝ), 0 ≤ v →
      sectionBudget n (NestedSampling.completed n H) v ≤
        C * (1+v) * Real.sqrt (population n) := by
  refine ⟨Real.exp (8*H) * 6, by positivity, fun n v hv => ?_⟩
  have hn : 2 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp : 0 < population n := by linarith
  have hs : 1 ≤ Real.sqrt (population n) := by
    nlinarith [Real.sq_sqrt hp.le, Real.sqrt_nonneg (population n)]
  have hlog : Real.log (population n ^ 2 + 1) ≤ 3 * Real.log (population n) := by
    have h3 : population n ^ 2 + 1 ≤ population n ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_right hn (sq_nonneg (population n))]
    simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log (by positivity) h3
  have ht := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp)
  rw [Real.log_sqrt hp.le] at ht
  have hb : 2 + Real.log (population n ^ 2 + 1) + v ≤ 6 * (1+v) * Real.sqrt (population n) := by
    nlinarith [mul_le_mul_of_nonneg_left hs hv]
  unfold sectionBudget
  refine (mul_le_mul (sectionBudget_factor_le hH n) hb ?_ (Real.exp_pos _).le).trans_eq (by ring)
  have := Real.log_nonneg (show 1 ≤ population n ^ 2 + 1 by linarith [sq_nonneg (population n)])
  positivity

end ParticleReview.Growing
