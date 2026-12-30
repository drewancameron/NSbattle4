module

public import ParticleSectionMaxShell

/-! # Scale of the historical shell budget on a fixed horizon

The count threshold of `historical_shell_confidence` with a logarithmic
excess is at most a constant multiple of log N through ⌊NH⌋ events. It is
therefore negligible on the root-population scale while the failure
probability is an arbitrary inverse power of the population. -/

@[expose] public section
noncomputable section
open NestedSampling Filter Topology
namespace ParticleReview.Growing

/-- The level in `historical_shell_confidence` through event k with excess t. -/
def sectionBudget (n k : ℕ) (t : ℝ) : ℝ :=
  (1+2/(n+1:ℝ)*2)^k * (2 + Real.log (population n ^ 2 + 1) + t)

/-- The failure probability at excess A log N is the inverse power N^(-A). -/
theorem sectionBudget_tail (A : ℝ) (n : ℕ) :
    Real.exp (-(A * Real.log (population n))) = population n ^ (-A) := by
  have hN : 0 < population n := by unfold population; positivity
  rw [Real.rpow_def_of_pos hN]
  congr 1
  ring

/-- The growth factor through ⌊NH⌋ events is bounded by exp (8H) on every row. -/
theorem sectionBudget_factor_le {H : ℝ} (hH : 0 ≤ H) (n : ℕ) :
    (1+2/(n+1:ℝ)*2)^(NestedSampling.completed n H) ≤ Real.exp (8*H) := by
  have hN0 : (0:ℝ) < population n := by unfold population; positivity
  have hk : (NestedSampling.completed n H : ℝ) ≤ population n * H :=
    Nat.floor_le (mul_nonneg hN0.le hH)
  have hx : 1+2/(n+1:ℝ)*2 ≤ Real.exp (2/(n+1:ℝ)*2) := by
    linarith [Real.add_one_le_exp (2/(n+1:ℝ)*2)]
  refine (pow_le_pow_left₀ (by positivity) hx _).trans ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  have hn : (0:ℝ) < n+1 := by positivity
  rw [show (NestedSampling.completed n H : ℝ) * (2/(n+1:ℝ)*2) =
      4 * NestedSampling.completed n H / (n+1) by ring, div_le_iff₀ hn]
  unfold population at hk
  nlinarith [mul_nonneg hH (Nat.cast_nonneg (α := ℝ) n)]

/-- At excess A log N the budget through ⌊NH⌋ events is o(√N), for every real A. -/
theorem sectionBudget_small {H : ℝ} (hH : 0 ≤ H) (A : ℝ) :
    Tendsto (fun n => sectionBudget n (NestedSampling.completed n H)
      (A * Real.log (population n)) / Real.sqrt (population n)) atTop (𝓝 0) := by
  have hN : Tendsto (fun n : ℕ => population n) atTop atTop := by
    simp only [population]
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n => Real.log (population n) / Real.sqrt (population n))
      atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).tendsto_div_nhds_zero.comp hN
    refine h.congr fun n => ?_
    rw [Real.sqrt_eq_rpow]
    rfl
  have hinv : Tendsto (fun n => 1 / Real.sqrt (population n)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hN)).congr fun n => by
      simp [one_div]
  have hb : Tendsto (fun n => Real.exp (8*H) *
      ((2 + Real.log 2) * (1 / Real.sqrt (population n)) +
        (2+|A|) * (Real.log (population n) / Real.sqrt (population n)))) atTop (𝓝 0) := by
    have h := ((hinv.const_mul (2 + Real.log 2)).add
      (hlog.const_mul (2+|A|))).const_mul (Real.exp (8*H))
    simp only [mul_zero, add_zero] at h
    exact h
  refine squeeze_zero_norm (fun n => ?_) hb
  have hN0 : (0:ℝ) < population n := by unfold population; positivity
  have hN1 : (1:ℝ) ≤ population n := by
    unfold population
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hs : 0 < Real.sqrt (population n) := Real.sqrt_pos.mpr hN0
  have hL : 0 ≤ Real.log (population n) := Real.log_nonneg hN1
  have hl0 : 0 ≤ Real.log (population n ^ 2 + 1) :=
    Real.log_nonneg (by nlinarith [sq_nonneg (population n)])
  have hsq : Real.log (population n ^ 2) = 2 * Real.log (population n) := by
    rw [Real.log_pow]
    norm_num
  have hl2 : Real.log (population n ^ 2 + 1) ≤
      Real.log 2 + 2 * Real.log (population n) := by
    rw [← hsq, ← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have habs : |2 + Real.log (population n ^ 2 + 1) + A * Real.log (population n)| ≤
      2 + Real.log 2 + (2+|A|) * Real.log (population n) := by
    have h1 : |A * Real.log (population n)| = |A| * Real.log (population n) := by
      rw [abs_mul, abs_of_nonneg hL]
    have h3 := abs_le.mp h1.le
    rw [abs_le]
    constructor <;> nlinarith [h3.1, h3.2]
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hs, sectionBudget, abs_mul,
    abs_of_nonneg (by positivity)]
  calc
    _ ≤ Real.exp (8*H) *
        (2 + Real.log 2 + (2+|A|) * Real.log (population n)) /
          Real.sqrt (population n) := by
      gcongr
      exact sectionBudget_factor_le hH n
    _ = _ := by ring

end ParticleReview.Growing
