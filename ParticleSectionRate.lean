module

public import ParticleSectionScale

/-! # Direct-row concentration on a fixed horizon

The tilt and the noise budget absorb the finite union over event pairs.
The combined record budget is sublinear in the population. -/

@[expose] public section
noncomputable section
open NestedSampling Filter Topology
namespace ParticleReview.Growing

def tiltN (n : ℕ) := Real.sqrt (Real.log (population n) / population n)

def noiseBudget (n : ℕ) (H A : ℝ) :=
  (A + H + 6) * Real.sqrt (population n * Real.log (population n))

def recordBudget (n : ℕ) (H A : ℝ) :=
  noiseBudget n H A + 1 + 5 * sectionBudget n (NestedSampling.completed n H)
    (A * Real.log (population n))

private theorem pop_two (n : ℕ) : 2 ≤ population n := by
  unfold population
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem tiltN_bounds (n : ℕ) : 0 < tiltN n ∧ tiltN n ≤ 1 := by
  have hn : 1 < population n := by linarith [pop_two n]
  have hp : 0 < population n := by linarith
  have hl := Real.log_pos hn
  unfold tiltN
  refine ⟨by positivity, ?_⟩
  exact (Real.sqrt_le_iff.mpr ⟨zero_le_one, (div_le_iff₀ hp).mpr
    (by linarith [Real.log_le_sub_one_of_pos hp])⟩)

theorem tiltN_mul_noiseBudget (n : ℕ) (H A : ℝ) :
    tiltN n * noiseBudget n H A = (A + H + 6) * Real.log (population n) := by
  have hp : 0 < population n := by linarith [pop_two n]
  have hl : 0 ≤ Real.log (population n) := Real.log_nonneg (by linarith [pop_two n])
  rw [tiltN,noiseBudget,mul_left_comm,← Real.sqrt_mul (by positivity),
    show Real.log (population n) / population n * (population n * Real.log (population n)) =
      Real.log (population n)^2 by field_simp,Real.sqrt_sq hl]

theorem noiseBudget_log {H A : ℝ} (hH : 0 ≤ H) (hA : 0 ≤ A) (n : ℕ) :
    Real.log (population n ^ 2 + 1) ≤ tiltN n * noiseBudget n H A := by
  have hn := pop_two n
  have hl : 0 ≤ Real.log (population n) := Real.log_nonneg (by linarith)
  rw [tiltN_mul_noiseBudget]
  calc
    _ ≤ Real.log (population n ^ 3) := by
      apply Real.log_le_log (by positivity)
      nlinarith [mul_nonneg (sq_nonneg (population n)) (sub_nonneg.mpr hn)]
    _ ≤ _ := by
      rw [Real.log_pow]
      exact mul_le_mul_of_nonneg_right (by norm_num; linarith) hl

theorem noiseBudget_tail {H A : ℝ} (hH : 0 ≤ H) (_hA : 0 ≤ A) (n : ℕ) :
    4 * (NestedSampling.completed n H + 1 : ℝ) * (NestedSampling.completed n H + 2 : ℝ) *
      Real.exp ((population n + NestedSampling.completed n H) * tiltN n ^ 2 -
        tiltN n * noiseBudget n H A) ≤ 4 * (H+1)^2 * population n ^ (-A) := by
  let k := NestedSampling.completed n H
  have hn := pop_two n
  have hp : 0 < population n := by linarith
  have hl : 0 ≤ Real.log (population n) := Real.log_nonneg (by linarith)
  have hk : (k : ℝ) ≤ population n * H := Nat.floor_le (mul_nonneg hp.le hH)
  have hk₁ : (k : ℝ) + 1 ≤ (H+1) * population n := by linarith
  have hk₂ : (k : ℝ) + 2 ≤ (H+1) * population n := by linarith
  have he : (population n + k) * tiltN n ^ 2 - tiltN n * noiseBudget n H A ≤
      -(A * Real.log (population n)) - 2 * Real.log (population n) := by
    rw [tiltN_mul_noiseBudget,tiltN,Real.sq_sqrt (by positivity)]
    have hm := mul_le_mul_of_nonneg_right hk (div_nonneg hl hp.le)
    rw [mul_comm (population n) H, mul_assoc, mul_div_cancel₀ _ hp.ne'] at hm
    rw [add_mul,mul_div_cancel₀ _ hp.ne']
    linarith
  calc
    _ ≤ 4 * ((H+1) * population n) * ((H+1) * population n) *
          Real.exp (-(A * Real.log (population n)) - 2 * Real.log (population n)) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hk₁ (by norm_num)) hk₂
        (by positivity) (by positivity)) (Real.exp_le_exp.mpr he) (by positivity) (by positivity)
    _ = _ := by
      rw [Real.exp_sub,sectionBudget_tail,show 2 * Real.log (population n) =
        Real.log (population n ^ 2) by rw [Real.log_pow]; norm_num,Real.exp_log (by positivity)]
      field_simp

theorem recordBudget_small {H : ℝ} (hH : 0 ≤ H) (A : ℝ) :
    Tendsto (fun n => recordBudget n H A / population n) atTop (𝓝 0) := by
  have hN : Tendsto (fun n : ℕ => population n) atTop atTop := by
    simp only [population]
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have ht : Tendsto tiltN atTop (𝓝 0) := by
    have hl := (isLittleO_log_rpow_atTop (r := 1) zero_lt_one).tendsto_div_nhds_zero.comp hN
    unfold tiltN; simpa [Function.comp_def] using hl.sqrt
  have hi : Tendsto (fun n => (population n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hN
  have hs : Tendsto (fun n => (Real.sqrt (population n))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hN)
  have h := ((ht.const_mul (A + H + 6)).add hi).add
    (((sectionBudget_small hH A).mul hs).const_mul 5)
  simp only [mul_zero,add_zero] at h
  refine h.congr fun n => ?_
  have hp : 0 < population n := by linarith [pop_two n]
  have hl : 0 ≤ Real.log (population n) := Real.log_nonneg (by linarith [pop_two n])
  have hr := Real.sqrt_pos.mpr hp
  rw [recordBudget,noiseBudget,tiltN,Real.sqrt_div hl,Real.sqrt_mul hp.le]
  field_simp
  rw [Real.sq_sqrt hp.le]
  ring_nf
  rw [Real.sq_sqrt hp.le]

end ParticleReview.Growing
