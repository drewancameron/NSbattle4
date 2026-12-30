module

public import ParticleSharedSubpower

/-! # Shared pool sizes for arbitrary polynomial comparison rates

The order d specifies the power of the population multiplying the
disagreement probability. One superpolynomial pool works for every
fixed order. -/

@[expose] public section
noncomputable section
open NestedSampling Filter Topology
namespace ParticleReview.Shared

/-- N^(d+1) with overhead exp((log N)^(3/4)), rounded down. -/
def orderPool (d : ℕ) (n : ℕ) : ℕ :=
  ⌊population n ^ (d+1) *
    Real.exp (Real.sqrt (slowRoot n) * slowRoot n)⌋₊

/-- The Boolean choices are the first two orders. -/
theorem orderPool_toNat (moments : Bool) :
    orderPool moments.toNat = subpowerPool moments := rfl

theorem orderPool_lower (d : ℕ) (A : ℝ) :
    ∀ᶠ n in atTop, population n ^ (d+1) * Real.exp (A * slowRoot n)
      ≤ (orderPool d n : ℝ) + 1 := by
  filter_upwards [(Real.tendsto_sqrt_atTop.comp slowRoot_tendsto).eventually
    (eventually_ge_atTop A)] with n hn
  have h : 0 ≤ population n := by unfold population; positivity
  refine le_trans ?_ (Nat.lt_floor_add_one _).le
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hn (slowRoot_nonneg n))) (by positivity)

/-- The same choice is eventually below each fixed extra power. -/
theorem orderPool_upper (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (orderPool d n : ℝ) ≤
      population n ^ ((d : ℝ) + 1 + ε) := by
  filter_upwards [(Real.tendsto_sqrt_atTop.comp slowRoot_tendsto).eventually
    (eventually_ge_atTop (1/ε))] with n hn
  have h : 0 < population n := by unfold population; positivity
  have hs := slowRoot_nonneg n
  have he : Real.sqrt (slowRoot n) ≤ ε * slowRoot n := by
    have ht : 1 ≤ ε * Real.sqrt (slowRoot n) := (div_le_iff₀' hε).mp hn
    have hu := mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg (slowRoot n))
    rwa [one_mul,mul_assoc,Real.mul_self_sqrt hs] at hu
  rw [Real.rpow_add h,Real.rpow_add_one h.ne',Real.rpow_natCast,Real.rpow_def_of_pos h]
  refine (Nat.floor_le (by positivity : 0 ≤ population n ^ (d+1) *
    Real.exp (Real.sqrt (slowRoot n) * slowRoot n))).trans ?_
  rw [pow_succ]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  rw [← slowRoot_mul_self,mul_comm _ ε,← mul_assoc]
  exact mul_le_mul_of_nonneg_right he hs

/-- Once the square root of the log population exceeds A, one extra
population factor absorbs the exponential overhead. -/
theorem orderPool_of_superpower {m : ℕ → ℕ}
    (hm : ∀ k : ℕ, ∀ᶠ n in atTop, population n ^ k ≤ (m n : ℝ) + 1)
    (d : ℕ) (A : ℝ) :
    ∀ᶠ n in atTop, population n ^ (d+1) * Real.exp (A * slowRoot n) ≤ (m n : ℝ) + 1 := by
  filter_upwards [slowRoot_tendsto.eventually (eventually_ge_atTop A), hm (d+2)]
    with n hn hmn
  have h : 0 < population n := by unfold population; positivity
  refine le_trans ?_ hmn
  rw [pow_succ _ (d+1)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    Real.exp (A * slowRoot n) ≤ Real.exp (slowRoot n * slowRoot n) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hn (slowRoot_nonneg n))
    _ = population n := by rw [slowRoot_mul_self,Real.exp_log h]

end ParticleReview.Shared
