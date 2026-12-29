module

public import ParticleTimeTravelCountRate
public import ParticleTimeTravelKernelStrip

/-! # A radius, a separation and their travel ratio

One epoch has two halves. The radius has two more factors of log N
than the duration divided by N. The midpoint volume bound fixes the
separation. Every positive integer power of their ratio is eventually
at most the population.
-/

@[expose] public section
noncomputable section
open Real Filter NestedSampling
namespace ParticleReview.Shrinking

/-- Spatial allowance on all ancestral paths inside one epoch. -/
def timeTravelRadius (T n : ℕ) : ℝ := (log (population n))^(T+4)

variable {d : ℕ} (M : Model d)

/-- Separation supplied by the tube estimate with constant C. -/
def timeTravelGapScale (C : ℝ) (n : ℕ) : ℝ :=
  ((1/log (population n))/(4*timeTravelPeak M)) / (2*C*timeTravelRadius M.T n^(d-1))

/-- Required travel to separation ratio in the geometric estimate. -/
def timeTravelRatio (C : ℝ) (n : ℕ) : ℝ :=
  8*timeTravelRadius M.T n / timeTravelGapScale M C n

theorem time_travel_log_large (a : ℝ) : ∀ᶠ n in atTop, a ≤ log (population n) :=
  (tendsto_log_atTop.comp (show Tendsto population atTop atTop from
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop)).eventually_ge_atTop a

theorem time_travel_log_power (c : ℝ) (k : ℕ) :
    ∀ᶠ n in atTop, c * (log (population n))^k ≤ population n := by
  have ht : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  filter_upwards [((tendsto_exp_div_pow_atTop k).comp
    (tendsto_log_atTop.comp ht)).eventually_ge_atTop c,time_travel_log_large 1] with n hn hl
  have hN : 0 < population n := by unfold population; positivity
  have hlog := zero_lt_one.trans_le hl
  have h : c ≤ exp (log (population n)) / (log (population n))^k := hn
  rwa [exp_log hN,le_div_iff₀ (by positivity)] at h

theorem timeTravelRadius_pos (T n : ℕ) : 0 < timeTravelRadius T n := by
  have hN : 1 < population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  exact pow_pos (log_pos hN) _

theorem timeTravelGapScale_pos {C : ℝ} (hC : 0 < C) (n : ℕ) : 0 < timeTravelGapScale M C n := by
  have hN : 1 < population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have h := log_pos hN
  have hQ := timeTravelPeak_pos M
  have hR := timeTravelRadius_pos M.T n
  unfold timeTravelGapScale
  positivity

theorem time_travel_ratio_power (C : ℝ) (p : ℕ) :
    ∀ᶠ n in atTop, timeTravelRatio M C n ^ p ≤ population n := by
  let k := M.T+4 + (M.T+4)*(d-1) + 1
  let c := 64*C*timeTravelPeak M
  filter_upwards [time_travel_log_power (c^p) (k*p)] with n hn
  have heq : timeTravelRatio M C n = c * (log (population n))^k := by
    unfold timeTravelRatio timeTravelGapScale timeTravelRadius k c
    rw [pow_add _ (M.T+4 + (M.T+4)*(d-1)) 1,pow_add _ (M.T+4) ((M.T+4)*(d-1)),pow_mul _ (M.T+4) (d-1),pow_one]
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,one_mul]
    ring
  rwa [heq,mul_pow,← pow_mul]

theorem time_travel_ratio_large {C : ℝ} (hC : 0 < C) :
    ∀ᶠ n in atTop, 1 ≤ timeTravelRatio M C n ∧
      (timeTravelGapScale M C n)⁻¹ ≤ timeTravelRatio M C n := by
  have hQ := timeTravelPeak_pos M
  filter_upwards [time_travel_log_large 1,time_travel_log_large (1/(8*C*timeTravelPeak M))]
    with n hl hn
  have hR : 1 ≤ timeTravelRadius M.T n := one_le_pow₀ hl
  have he : 1 ≤ (timeTravelGapScale M C n)⁻¹ := by
    have h : 1 ≤ 8*C*timeTravelPeak M*log (population n) :=
      (div_le_iff₀' (by positivity)).mp hn
    refine (one_le_mul_of_one_le_of_one_le h (one_le_pow₀ (n := d-1) hR)).trans_eq ?_
    unfold timeTravelGapScale
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,one_mul]
    ring
  suffices (timeTravelGapScale M C n)⁻¹ ≤ timeTravelRatio M C n from ⟨he.trans this,this⟩
  unfold timeTravelRatio
  rw [div_eq_mul_inv]
  exact le_mul_of_one_le_left (zero_le_one.trans he) (by linarith only [hR])

theorem time_travel_length (T : ℕ) :
    ∀ᶠ n in atTop, 0 < 2*timeTravelHalf T n ∧
      ((2*timeTravelHalf T n : ℕ):ℝ) ≤ 4*population n*(log (population n))^(T+2) := by
  filter_upwards [time_travel_log_large 1] with n hn
  let N := population n
  have hN : 1 ≤ N := by unfold N population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have h : 1 ≤ N*(log N)^(T+2) := one_le_mul_of_one_le_of_one_le hN (one_le_pow₀ hn)
  have hb : 0 < N*(log N)^(T+2) := zero_lt_one.trans_le h
  refine ⟨Nat.mul_pos (by decide) (Nat.ceil_pos.mpr hb),?_⟩
  rw [Nat.cast_mul,Nat.cast_ofNat]
  change 2 * (⌈N*(log N)^(T+2)⌉₊ : ℝ) ≤ 4*N*(log N)^(T+2)
  linarith only [h,Nat.ceil_lt_add_one hb.le]

/-- The motion and visit prefactors are absorbed by a quarter
of the radius, for any fixed coefficient. -/
theorem time_travel_radius_growth (T : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ n in atTop,
      C * ((2*timeTravelHalf T n : ℕ):ℝ) / population n ≤ timeTravelRadius T n / 4 := by
  filter_upwards [time_travel_length T,time_travel_log_large 1,time_travel_log_large (16*C)]
    with n hn hl hc
  have hN : 0 < population n := by unfold population; positivity
  have hlog := zero_lt_one.trans_le hl
  have h : 16*C ≤ log (population n)^2 := by nlinarith only [hl,hc]
  rw [div_le_iff₀ hN]
  refine (mul_le_mul_of_nonneg_left hn.2 hC).trans ?_
  unfold timeTravelRadius
  rw [show T+4 = T+2+2 by omega,pow_add _ (T+2) 2]
  linarith only [mul_le_mul_of_nonneg_right h
    (show 0 ≤ population n*(log (population n))^(T+2) by positivity)]

theorem time_travel_radius_log (T : ℕ) :
    ∀ᶠ n in atTop, log (population n) ≤ timeTravelRadius T n / 4 := by
  filter_upwards [time_travel_log_large 4] with n hn
  have hl : 1 ≤ log (population n) := by linarith
  have h : log (population n)^2 ≤ timeTravelRadius T n :=
    pow_le_pow_right₀ hl (by omega : 2 ≤ T+4)
  nlinarith only [h,hn]

end ParticleReview.Shrinking
