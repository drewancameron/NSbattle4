module

public import ParticleSharedRate

/-! # A subpolynomial factor above the population power

A fixed Hölder exponent above one costs a fixed extra power of the
population in the section budget. Letting the exponent tend to one at the
rate `1/√(log N)` replaces that power by a factor `exp (A √(log N))` for
every `A`, which is smaller than every positive power of the population.

With `r = √(log N)` the exponents are `p = 1 + 1/(1+r)` and `q = 2 + r`.
On a row satisfying the pool hypothesis at `A = 2 (d + 3 + 2H)` the budget is
at most `2H exp (4H+1) exp (-r)`. -/

@[expose] public section
noncomputable section
open NestedSampling Filter Topology
namespace ParticleReview.Shared

/-- The square root of the logarithm of the population. -/
def slowRoot (n : ℕ) : ℝ := Real.sqrt (Real.log (population n))

/-- The Hölder exponent, decreasing to one. -/
def slowP (n : ℕ) : ℝ := 1 + 1/(1 + slowRoot n)

/-- The conjugate exponent, increasing to infinity. -/
def slowQ (n : ℕ) : ℝ := 2 + slowRoot n

/-- The constant in the exponential overhead needed for power `d`. -/
def slowConstant (d : ℕ) (H : ℝ) : ℝ := 2 * ((d : ℝ) + 3 + 2*H)

variable {H : ℝ} {m : ℕ → ℕ}

theorem slowRoot_nonneg (n : ℕ) : 0 ≤ slowRoot n := Real.sqrt_nonneg _

theorem slowRoot_mul_self (n : ℕ) :
    slowRoot n * slowRoot n = Real.log (population n) :=
  Real.mul_self_sqrt (Real.log_nonneg (by unfold population; linarith [n.cast_nonneg (α := ℝ)]))

theorem slowRoot_tendsto : Tendsto slowRoot atTop atTop := by
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_mono (fun n => show (n:ℝ) ≤ population n by unfold population; simp)
      tendsto_natCast_atTop_atTop
  exact Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp hN)

theorem slow_conjugate (n : ℕ) : (slowP n).HolderConjugate (slowQ n) := by
  have hr := slowRoot_nonneg n
  rw [Real.holderConjugate_iff]
  unfold slowP slowQ
  refine ⟨by have : 0 < 1/(1 + slowRoot n) := by positivity
             linarith, ?_⟩
  field_simp
  ring

theorem slowP_sub (n : ℕ) : 1 + 1/(slowP n - 1) = slowQ n := by
  have hr := slowRoot_nonneg n
  unfold slowP slowQ
  field_simp
  ring

theorem slowP_inv (n : ℕ) : 1/slowP n = (1 + slowRoot n)/(2 + slowRoot n) := by
  have hr := slowRoot_nonneg n
  unfold slowP
  field_simp
  ring

/-- The scalar inequality behind the choice of exponents. -/
private theorem slow_exponent {r L D A u q : ℝ} (hr : 0 ≤ r) (hL : r * r = L)
    (hH : 0 ≤ H) (hD : 0 ≤ D) (hA : A = 2 * (D + 2 + 2*H)) (hq : q = 2 + r)
    (hu : u = (1 + r)/(2 + r)) :
    D * L + 2*q*H + (Real.log q - D * L - A * r) * u ≤ 4*H + 1 - r := by
  have h2 : 0 < 2 + r := by linarith
  have hu0 : 1/2 ≤ u := by
    rw [hu,div_le_div_iff₀ two_pos h2]
    linarith
  have hu1 : u ≤ 1 := by
    rw [hu,div_le_one h2]
    linarith
  have hlog0 : 0 ≤ Real.log q := Real.log_nonneg (by linarith)
  have hlog1 : Real.log q ≤ 1 + r := by
    have := Real.log_le_sub_one_of_pos (show 0 < q by linarith)
    linarith
  have h1 : D * L * (1 - u) ≤ D * r := by
    have he : 1 - u = 1/(2 + r) := by
      rw [hu]
      field_simp
      ring
    rw [he,mul_one_div,div_le_iff₀ h2,← hL]
    nlinarith [mul_nonneg hD hr]
  have h3 : Real.log q * u ≤ 1 + r :=
    (mul_le_of_le_one_right hlog0 hu1).trans hlog1
  have hAr : 0 ≤ A * r := by
    rw [hA]
    positivity
  have h4 : A * r / 2 ≤ A * r * u := by nlinarith
  have h5 : A * r / 2 = (D + 2 + 2*H) * r := by
    rw [hA]
    ring
  nlinarith

/-- The budget on one row whose pool satisfies the hypothesis at the
constant `slowConstant d H`. -/
theorem slow_term (d : ℕ) (hH : 0 ≤ H) (n : ℕ) {M : ℝ}
    (hM : population n ^ (d+1) * Real.exp (slowConstant d H * slowRoot n) ≤ M) :
    population n ^ d * ((completed n H : ℝ) * 2 *
      Real.exp (2*slowQ n*completed n H/population n) *
      (((1+1/(slowP n-1)) / M) ^ (1/slowP n))) ≤
      H * 2 * Real.exp (4*H+1) * Real.exp (-slowRoot n) := by
  have hr := slowRoot_nonneg n
  have hN : 0 < population n := by unfold population; positivity
  have hq : 0 < slowQ n := by unfold slowQ; linarith
  have hu : 0 ≤ (1 + slowRoot n)/(2 + slowRoot n) := by positivity
  have hl : (completed n H : ℝ) ≤ population n * H := Nat.floor_le (mul_nonneg hN.le hH)
  have he : Real.exp (2*slowQ n*completed n H/population n) ≤ Real.exp (2*slowQ n*H) := by
    rw [Real.exp_le_exp,div_le_iff₀ hN,mul_assoc (2*slowQ n) H]
    rw [mul_comm H]
    exact mul_le_mul_of_nonneg_left hl (mul_nonneg zero_le_two hq.le)
  have hpow : population n ^ (d+1) =
      Real.exp (((d+1 : ℕ) : ℝ) * Real.log (population n)) := by
    rw [Real.exp_nat_mul,Real.exp_log hN]
  have hbase : slowQ n /
        (population n ^ (d+1) * Real.exp (slowConstant d H * slowRoot n)) =
      Real.exp (Real.log (slowQ n) - ((d+1 : ℕ) : ℝ) * Real.log (population n) -
        slowConstant d H * slowRoot n) := by
    rw [Real.exp_sub,Real.exp_sub,Real.exp_log hq,← hpow,div_div]
  have hpos : 0 < population n ^ (d+1) *
      Real.exp (slowConstant d H * slowRoot n) := by positivity
  have hMpos : 0 < M := hpos.trans_le hM
  have hX : (slowQ n / M) ^ ((1 + slowRoot n)/(2 + slowRoot n)) ≤
      Real.exp ((Real.log (slowQ n) - ((d+1 : ℕ) : ℝ) * Real.log (population n) -
        slowConstant d H * slowRoot n) * ((1 + slowRoot n)/(2 + slowRoot n))) := by
    rw [Real.exp_mul,← hbase]
    exact Real.rpow_le_rpow (div_nonneg hq.le hMpos.le)
      (div_le_div_of_nonneg_left hq.le hpos hM) hu
  rw [slowP_sub,slowP_inv]
  calc
    _ ≤ population n ^ d * (population n * H * 2 * Real.exp (2*slowQ n*H) *
        Real.exp ((Real.log (slowQ n) - ((d+1 : ℕ) : ℝ) * Real.log (population n) -
          slowConstant d H * slowRoot n) * ((1 + slowRoot n)/(2 + slowRoot n)))) := by
      have h0 : 0 ≤ (slowQ n / M) ^ ((1 + slowRoot n)/(2 + slowRoot n)) :=
        Real.rpow_nonneg (div_nonneg hq.le (hMpos.le)) _
      gcongr
    _ = H * 2 * Real.exp (((d+1 : ℕ) : ℝ) * Real.log (population n) + 2*slowQ n*H +
        (Real.log (slowQ n) - ((d+1 : ℕ) : ℝ) * Real.log (population n) -
          slowConstant d H * slowRoot n) * ((1 + slowRoot n)/(2 + slowRoot n))) := by
      rw [Real.exp_add,Real.exp_add,← hpow]
      ring
    _ ≤ H * 2 * Real.exp (4*H + 1 - slowRoot n) := by
      gcongr
      refine slow_exponent hr (slowRoot_mul_self n) hH (by positivity) ?_ rfl rfl
      unfold slowConstant
      push_cast
      ring
    _ = _ := by
      rw [sub_eq_add_neg,Real.exp_add]
      ring

/-- The explicit exponents give a vanishing section budget for every pool
whose size exceeds `N^(d+1) exp (A √(log N))` eventually for each `A`. Only
the constant `slowConstant d H` is used. -/
theorem slow_rate_explicit (d : ℕ) (hH : 0 ≤ H)
    (hm : ∀ᶠ n in atTop, population n ^ (d+1) *
      Real.exp (slowConstant d H * Real.sqrt (Real.log (population n))) ≤ (m n : ℝ) + 1) :
    Tendsto (fun n => population n ^ d * ((completed n H : ℝ) * 2 *
      Real.exp (2*slowQ n*completed n H/population n) *
      (((1+1/(slowP n-1)) / ((m n : ℝ) + 1)) ^ (1/slowP n)))) atTop (𝓝 0) := by
  have ht := (Real.tendsto_exp_neg_atTop_nhds_zero.comp slowRoot_tendsto).const_mul
    (H * 2 * Real.exp (4*H+1))
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_ ht
  · have hN : 0 < population n := by unfold population; positivity
    have hc : 0 ≤ 1 + 1/(slowP n - 1) := by
      rw [slowP_sub]
      unfold slowQ
      linarith [slowRoot_nonneg n]
    positivity
  filter_upwards [hm] with n hn
  exact slow_term d hH n hn

/-- Pools larger than `N^(d+1)` by every factor `exp (A √(log N))` have a
vanishing section budget along Hölder exponents tending to one. -/
theorem slow_rate (d : ℕ) {H : ℝ} (hH : 0 ≤ H) {m : ℕ → ℕ}
    (hm : ∀ A : ℝ, ∀ᶠ n in atTop, (population n)^(d+1) *
      Real.exp (A * Real.sqrt (Real.log (population n))) ≤ (m n : ℝ) + 1) :
    ∃ p q : ℕ → ℝ, (∀ n, (p n).HolderConjugate (q n)) ∧
      Tendsto (fun n => population n ^ d * ((completed n H : ℝ) * 2 *
        Real.exp (2*q n*completed n H/population n) *
        (((1+1/(p n-1)) / ((m n : ℝ) + 1)) ^ (1/p n)))) atTop (𝓝 0) :=
  ⟨slowP,slowQ,slow_conjugate,slow_rate_explicit d hH (hm _)⟩

end ParticleReview.Shared
