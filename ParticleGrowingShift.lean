module

public import ParticleGrowingComparison
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # The deterministic shift at widths of order √N

At a grid point with jp → t and width / √N → c, logarithmic time exceeds
sequential event time by (tc/2 + o(1))/√N. This gives the opposite sign
for a discrete unit record centered at the continuous fluid value.
These are deterministic comparisons of clocks and centers. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set NestedSampling
open scoped Topology
namespace ParticleReview.Growing
variable {d n : ℕ}

theorem step_second_order (k : Width n) :
    |(step k - fraction k) / fraction k ^ 2 - 1/2| ≤ fraction k / (1 - fraction k) := by
  have hp := fraction_pos k
  have hp' : |fraction k| < 1 := (abs_of_pos hp).trans_lt (fraction_lt_one k)
  have h := Real.abs_log_sub_add_sum_range_le hp' 2
  norm_num [Finset.sum_range_succ,abs_of_pos hp] at h
  rw [show (step k - fraction k) / fraction k ^ 2 - 1/2 =
    -(fraction k + fraction k ^ 2 / 2 + Real.log (1-fraction k)) / fraction k ^ 2 by
      unfold step; field_simp; ring, abs_div, abs_neg, abs_of_pos (sq_pos_of_pos hp)]
  refine (div_le_div_of_nonneg_right h (sq_nonneg _)).trans_eq ?_
  field_simp [(sub_pos.mpr (fraction_lt_one k)).ne']

variable (K : ∀ n, Width n)

theorem step_second_order_limit (hp : Tendsto (fun n => fraction (K n)) atTop (𝓝 0)) :
    Tendsto (fun n => (step (K n) - fraction (K n)) / fraction (K n) ^ 2) atTop (𝓝 (1/2)) := by
  have h := hp.div (hp.const_sub 1) (by norm_num)
  rw [zero_div] at h
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h.eventually_lt_const hε] with n hn
  rw [Real.dist_eq]
  exact (step_second_order _).trans_lt hn

private theorem gap_factor (k : Width n) (j : ℕ) :
    (j * fraction k) * ((step k - fraction k) / fraction k ^ 2) *
      ((width k : ℝ) / Real.sqrt (population n)) =
      Real.sqrt (population n) * (time k j - j * fraction k) := by
  rw [← scaled_fraction_eq,time]
  field_simp [(fraction_pos k).ne']

theorem scaled_time_gap_limit {c t : ℝ}
    (hw : Tendsto (fun n => (width (K n) : ℝ) / Real.sqrt (population n)) atTop (𝓝 c))
    (J : ℕ → ℕ) (hJ : Tendsto (fun n => J n * fraction (K n)) atTop (𝓝 t)) :
    Tendsto (fun n => Real.sqrt (population n) * (time (K n) (J n) - J n * fraction (K n)))
      atTop (𝓝 (t*c/2)) := by
  have h := (hJ.mul (step_second_order_limit K (fraction_tendsto K hw))).mul hw
  rw [show t * (1/2) * c = t*c/2 by ring] at h
  exact h.congr fun n => gap_factor _ _

theorem scaled_time_gap_diverges {t : ℝ} (ht : 0 < t)
    (hp : Tendsto (fun n => fraction (K n)) atTop (𝓝 0))
    (hw : Tendsto (fun n => (width (K n) : ℝ) / Real.sqrt (population n)) atTop atTop)
    (J : ℕ → ℕ) (hJ : Tendsto (fun n => J n * fraction (K n)) atTop (𝓝 t)) :
    Tendsto (fun n => Real.sqrt (population n) * (time (K n) (J n) - J n * fraction (K n)))
      atTop atTop :=
  ((hJ.mul (step_second_order_limit K hp)).pos_mul_atTop (by positivity) hw).congr
    (fun n => gap_factor _ _)

theorem unit_center_shift (M : Model d) (k : Width n) (j : ℕ) :
    center M k j (fun _ => 1) - fluidRecordMean M (time k j) (fun _ => 1) =
      -(time k j - j * fraction k) := by
  have h := (borelInflow_fluidRecordLaw M (time k j)).1.mass _ ⟨time_nonneg k j,le_rfl⟩
  rw [← setIntegral_one_eq_measureReal, Measure.restrict_univ, integral_fluidRecordLaw] at h
  rw [center_one,h]
  ring

/-- The sign is negative when the discrete record is centered at the
continuous fluid value at logarithmic time. -/
theorem scaled_unit_center_shift (M : Model d) {c t : ℝ}
    (hw : Tendsto (fun n => (width (K n) : ℝ) / Real.sqrt (population n)) atTop (𝓝 c))
    (J : ℕ → ℕ) (hJ : Tendsto (fun n => J n * fraction (K n)) atTop (𝓝 t)) :
    Tendsto (fun n => Real.sqrt (population n) *
      (center M (K n) (J n) (fun _ => 1) -
        fluidRecordMean M (time (K n) (J n)) (fun _ => 1))) atTop (𝓝 (-(t*c/2))) := by
  simp_rw [unit_center_shift,mul_neg]
  exact (scaled_time_gap_limit K hw J hJ).neg

end ParticleReview.Growing
