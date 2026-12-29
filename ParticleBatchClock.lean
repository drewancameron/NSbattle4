module

public import ParticleBatchFluid

/-! # Two-death batch time and sequential event time

The deterministic time error is at most the deleted fraction times
elapsed batch time. We include the first grid point past the horizon. -/

@[expose] public section
noncomputable section
open Filter NestedSampling
open scoped Topology
namespace ParticleReview.Batch

theorem fraction_le_step (n : ℕ) : fraction n ≤ step n := by
  unfold step
  linarith [Real.log_le_sub_one_of_pos (sub_pos.mpr (fraction_lt_one n))]

theorem step_le (n : ℕ) : step n ≤ fraction n / (1 - fraction n) := by
  have hp := sub_pos.mpr (fraction_lt_one n)
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h
  refine h.trans_eq ?_
  field_simp
  ring

theorem step_mul_survivor_le (n : ℕ) : step n * (1 - fraction n) ≤ fraction n :=
  (le_div_iff₀ (sub_pos.mpr (fraction_lt_one n))).mp (step_le n)

theorem population_tendsto : Tendsto (fun n : ℕ => population (n+1)) atTop atTop := by
  have h : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  exact h.comp (tendsto_add_atTop_nat 1)

theorem fraction_tendsto : Tendsto fraction atTop (𝓝 0) :=
  population_tendsto.const_div_atTop 2

theorem step_tendsto : Tendsto step atTop (𝓝 0) := by
  have h := fraction_tendsto.div (fraction_tendsto.const_sub 1) (by norm_num)
  rw [zero_div] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le fraction_tendsto h fraction_le_step step_le

theorem fraction_div_step_tendsto :
    Tendsto (fun n => fraction n / step n) atTop (𝓝 1) := by
  have h := fraction_tendsto.const_sub 1
  rw [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds (fun n => ?_)
    (fun n => (div_le_one (step_pos n)).mpr (fraction_le_step n))
  exact (le_div_iff₀ (step_pos n)).mpr ((mul_comm _ _).trans_le (step_mul_survivor_le n))

theorem sequential_le_time (n j : ℕ) : j * fraction n ≤ time n j :=
  mul_le_mul_of_nonneg_left (fraction_le_step n) (Nat.cast_nonneg _)

theorem time_gap_le (n j : ℕ) :
    time n j - j * fraction n ≤ time n j * fraction n := by
  unfold time
  linarith [mul_le_mul_of_nonneg_left (step_mul_survivor_le n) (Nat.cast_nonneg (α := ℝ) j)]

theorem scaled_fraction_tendsto :
    Tendsto (fun n => Real.sqrt (population (n+1)) * fraction n) atTop (𝓝 0) := by
  apply ((Real.tendsto_sqrt_atTop.comp population_tendsto).const_div_atTop 2).congr
  intro n
  have hn : 0 < population (n+1) := by unfold population; positivity
  change 2 / Real.sqrt (population (n+1)) = _
  unfold fraction
  field_simp
  rw [Real.sq_sqrt hn.le]

theorem scaled_time_gap_uniform (H : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ j : ℕ, time n j ≤ H + step n →
      Real.sqrt (population (n+1)) * |time n j - j * fraction n| < ε := by
  have h := (step_tendsto.const_add H).mul scaled_fraction_tendsto
  rw [mul_zero] at h
  filter_upwards [h.eventually_lt_const hε] with n hn j hj
  rw [abs_of_nonneg (sub_nonneg.mpr (sequential_le_time n j))]
  refine lt_of_le_of_lt ?_ hn
  calc
    _ ≤ Real.sqrt (population (n+1)) * ((H + step n) * fraction n) :=
      mul_le_mul_of_nonneg_left ((time_gap_le n j).trans
        (mul_le_mul_of_nonneg_right hj (fraction_pos n).le)) (Real.sqrt_nonneg _)
    _ = _ := by ring

end ParticleReview.Batch
