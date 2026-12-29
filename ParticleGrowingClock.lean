module

public import ParticleGrowingFluid

/-! # Logarithmic time for vanishing batch fractions

The mesh shrinks and its drift coefficient tends to one whenever p → 0.
For widths o(√N) the difference from the sequential event clock also
vanishes after scaling by √N, including the point past the horizon. -/

@[expose] public section
noncomputable section
open Filter NestedSampling
open scoped Topology
namespace ParticleReview.Growing
variable {n : ℕ}

theorem fraction_le_step (k : Width n) : fraction k ≤ step k := by
  unfold step
  linarith [Real.log_le_sub_one_of_pos (sub_pos.mpr (fraction_lt_one k))]

theorem step_le (k : Width n) : step k ≤ fraction k / (1 - fraction k) := by
  have hp := sub_pos.mpr (fraction_lt_one k)
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h
  refine h.trans_eq ?_
  field_simp
  ring

theorem step_mul_survivor_le (k : Width n) : step k * (1 - fraction k) ≤ fraction k :=
  (le_div_iff₀ (sub_pos.mpr (fraction_lt_one k))).mp (step_le k)

theorem sequential_le_time (k : Width n) (j : ℕ) : j * fraction k ≤ time k j :=
  mul_le_mul_of_nonneg_left (fraction_le_step k) (Nat.cast_nonneg _)

theorem time_gap_le (k : Width n) (j : ℕ) :
    time k j - j * fraction k ≤ time k j * fraction k := by
  unfold time
  linarith [mul_le_mul_of_nonneg_left (step_mul_survivor_le k) (Nat.cast_nonneg (α := ℝ) j)]

theorem population_tendsto : Tendsto population atTop atTop :=
  tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop

theorem scaled_fraction_eq (k : Width n) :
    Real.sqrt (population n) * fraction k = (width k : ℝ) / Real.sqrt (population n) := by
  have hn : 0 < population n := by unfold population; positivity
  unfold fraction
  field_simp
  rw [Real.sq_sqrt hn.le]

variable (K : ∀ n, Width n)

theorem fraction_tendsto {c : ℝ}
    (hw : Tendsto (fun n => (width (K n) : ℝ) / Real.sqrt (population n)) atTop (𝓝 c)) :
    Tendsto (fun n => fraction (K n)) atTop (𝓝 0) := by
  apply (hw.div_atTop (Real.tendsto_sqrt_atTop.comp population_tendsto)).congr
  intro n
  change (width (K n) : ℝ) / Real.sqrt (population n) / Real.sqrt (population n) = _
  have hn : 0 < population n := by unfold population; positivity
  unfold fraction
  field_simp
  rw [Real.sq_sqrt hn.le]

theorem step_tendsto (hp : Tendsto (fun n => fraction (K n)) atTop (𝓝 0)) :
    Tendsto (fun n => step (K n)) atTop (𝓝 0) := by
  have h := hp.div (hp.const_sub 1) (by norm_num)
  rw [zero_div] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hp h
    (fun n => fraction_le_step (K n)) (fun n => step_le (K n))

theorem fraction_div_step_tendsto (hp : Tendsto (fun n => fraction (K n)) atTop (𝓝 0)) :
    Tendsto (fun n => fraction (K n) / step (K n)) atTop (𝓝 1) := by
  have h := hp.const_sub 1
  rw [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds (fun n => ?_)
    (fun n => (div_le_one (step_pos _)).mpr (fraction_le_step _))
  exact (le_div_iff₀ (step_pos _)).mpr ((mul_comm _ _).trans_le (step_mul_survivor_le _))

theorem scaled_fraction_tendsto {c : ℝ}
    (hw : Tendsto (fun n => (width (K n) : ℝ) / Real.sqrt (population n)) atTop (𝓝 c)) :
    Tendsto (fun n => Real.sqrt (population n) * fraction (K n)) atTop (𝓝 c) :=
  hw.congr fun n => (scaled_fraction_eq (K n)).symm

theorem scaled_step_tendsto {c : ℝ}
    (hw : Tendsto (fun n => (width (K n) : ℝ) / Real.sqrt (population n)) atTop (𝓝 c)) :
    Tendsto (fun n => Real.sqrt (population n) * step (K n)) atTop (𝓝 c) := by
  have h := (scaled_fraction_tendsto K hw).div
    (fraction_div_step_tendsto K (fraction_tendsto K hw)) (by norm_num)
  rw [div_one] at h
  refine h.congr (fun n => ?_)
  simp only [Pi.div_apply]
  field_simp [(step_pos (K n)).ne', (fraction_pos (K n)).ne']

theorem scaled_time_gap_uniform
    (hw : Tendsto (fun n => (width (K n) : ℝ) / Real.sqrt (population n)) atTop (𝓝 0))
    (H : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ j : ℕ, time (K n) j ≤ H + step (K n) →
      Real.sqrt (population n) * |time (K n) j - j * fraction (K n)| < ε := by
  have h := ((step_tendsto K (fraction_tendsto K hw)).const_add H).mul (scaled_fraction_tendsto K hw)
  rw [mul_zero] at h
  filter_upwards [h.eventually_lt_const hε] with n hn j hj
  rw [abs_of_nonneg (sub_nonneg.mpr (sequential_le_time (K n) j))]
  refine lt_of_le_of_lt ?_ hn
  calc
    _ ≤ Real.sqrt (population n) * ((H + step (K n)) * fraction (K n)) :=
      mul_le_mul_of_nonneg_left ((time_gap_le _ j).trans
        (mul_le_mul_of_nonneg_right hj (fraction_pos _).le)) (Real.sqrt_nonneg _)
    _ = _ := by ring

end ParticleReview.Growing
