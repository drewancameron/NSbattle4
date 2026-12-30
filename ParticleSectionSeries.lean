module

public import ParticleSectionScale

/-! # Summation inequalities for chaining

Three elementary bounds for a dyadic chaining argument. The weighted
geometric series with ratio 7/8 has an explicit telescoping remainder, the
failure probabilities exp (-l) sum to at most two, and a triangular sum over
a logarithmic number of levels is negligible on the root-population scale. -/

@[expose] public section
noncomputable section
open NestedSampling Filter Topology
namespace ParticleReview.Growing

/-- The weighted geometric sum with its explicit telescoping remainder. -/
theorem chainSeries_eq (D : ℕ) :
    (∑ l ∈ Finset.range D, (l+1:ℝ) * (7/8:ℝ)^l) = 64 - 8*(D+8)*(7/8:ℝ)^D := by
  induction D with
  | zero => norm_num
  | succ D ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    push_cast
    ring

/-- The weighted geometric sum with ratio 7/8 is at most 64 at every depth. -/
theorem chainSeries (D : ℕ) :
    (∑ l ∈ Finset.range D, (l+1:ℝ) * (7/8:ℝ)^l) ≤ 64 := by
  rw [chainSeries_eq]
  have h : (0:ℝ) ≤ 8*(D+8)*(7/8:ℝ)^D := by positivity
  linarith

/-- The reciprocal of e is at most one half. -/
theorem exp_neg_one_le_half : Real.exp (-1) ≤ 1/2 := by
  have h2 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have h1 : Real.exp (-1) * Real.exp 1 = 1 := by
    rw [← Real.exp_add]
    simp
  nlinarith [Real.exp_pos (-1)]

/-- The exponential failure sum with its explicit remainder. -/
theorem chainFailures_sharp (D : ℕ) :
    (∑ l ∈ Finset.range D, Real.exp (-(l:ℝ))) ≤ 2 - 2 * Real.exp (-(D:ℝ)) := by
  induction D with
  | zero => norm_num
  | succ D ih =>
    rw [Finset.sum_range_succ]
    have h1 : Real.exp (-((D+1:ℕ):ℝ)) = Real.exp (-(D:ℝ)) * Real.exp (-1) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    have h2 := mul_le_mul_of_nonneg_left exp_neg_one_le_half
      (Real.exp_pos (-(D:ℝ))).le
    rw [h1]
    linarith

/-- The failure probabilities exp (-l) sum to at most two at every depth. -/
theorem chainFailures (D : ℕ) :
    (∑ l ∈ Finset.range D, Real.exp (-(l:ℝ))) ≤ 2 := by
  have h := chainFailures_sharp D
  have hp := Real.exp_pos (-(D:ℝ))
  linarith

/-- The triangular sum of the first m positive integers. -/
theorem chainTriangle (m : ℕ) :
    (∑ l ∈ Finset.range m, (l+1:ℝ)) = m*(m+1)/2 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- A triangular sum over logarithmically many levels is at most a constant
multiple of the root of the population. -/
theorem chainLogBound : ∃ C : ℝ, 0 ≤ C ∧ ∀ n D : ℕ,
    (D:ℝ) ≤ 4 * (1 + Real.log (population n)) →
    (∑ l ∈ Finset.range (D+2), (l+1:ℝ)) ≤ C * Real.sqrt (population n) := by
  refine ⟨171, by norm_num, fun n D hD => ?_⟩
  have hN : (2:ℝ) ≤ population n := by
    have h0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    unfold population
    linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt (Real.sqrt (population n)) := ⟨_, rfl⟩
  have hs2 : s^2 = Real.sqrt (population n) := by
    rw [hs]
    exact Real.sq_sqrt (Real.sqrt_nonneg _)
  have hs4 : s^4 = population n := by
    rw [show s^4 = (s^2)^2 by ring, hs2]
    exact Real.sq_sqrt (by linarith)
  have hs1 : 1 ≤ s := by
    rw [hs, Real.one_le_sqrt, Real.one_le_sqrt]
    linarith
  have hlog : Real.log (population n) = 4 * Real.log s := by
    rw [← hs4, Real.log_pow]
    norm_num
  have hle : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hD0 : (0:ℝ) ≤ D := Nat.cast_nonneg D
  have hD1 : (D:ℝ) ≤ 16*s - 12 := by
    rw [hlog] at hD
    linarith
  have hprod : ((D:ℝ)+2)*((D:ℝ)+3) ≤ (16*s-10)*(16*s-9) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  rw [chainTriangle, ← hs2]
  push_cast
  nlinarith [sq_nonneg s]

end ParticleReview.Growing
