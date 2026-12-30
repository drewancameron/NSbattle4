module

public import ParticleSharedExamples
public import ParticleMenuCrossing

/-! # Explicit strict crossing and posterior contrast on the folded square

The score selects the lower half of the ranks. The lower quarter is
therefore a posterior event of probability one half, including when
its boundary is the limiting strict cut at tolerance one.
-/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Set
namespace ParticleReview.Shared.Square
open Pool.Square (rank measurable_rank map_rank)

def halfScore (x : ℝ × ℝ) : ℝ := if rank x < 1/2 then 1 else 0

def quarterMark (x : ℝ × ℝ) : ℝ := if rank x < 1/4 then 1 else 0

def plateauTime (δ : ℝ) := Real.log (2 * (1 + δ) / δ)

theorem measurable_halfScore : Measurable halfScore :=
  Measurable.ite (measurableSet_lt measurable_rank measurable_const)
    measurable_const measurable_const

theorem measurable_quarterMark : Measurable quarterMark :=
  Measurable.ite (measurableSet_lt measurable_rank measurable_const)
    measurable_const measurable_const

theorem halfScore_nonneg (x) : 0 ≤ halfScore x := by unfold halfScore; split <;> simp

theorem abs_halfScore (x) : |halfScore x| ≤ 1 := by unfold halfScore; split <;> simp

theorem abs_quarterMark (x) : |quarterMark x| ≤ 1 := by unfold quarterMark; split <;> simp

theorem halfScore_positive (x) : 0 < halfScore x ↔ rank x < 1/2 := by
  unfold halfScore
  split <;> simp_all

theorem strict_integral {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) :
    (∫ x, if rank x < a then (1:ℝ) else 0 ∂prior) = a := by
  have he : (∫ x, if rank x < a then (1:ℝ) else 0 ∂prior) =
      prior.real {x | rank x < a} :=
    integral_indicator_one (measurableSet_lt measurable_rank measurable_const)
  rw [he]
  change prior.real (rank ⁻¹' Iio a) = _
  rw [measureReal_def, ← Measure.map_apply measurable_rank measurableSet_Iio, map_rank,
    Mix.coin_true ⟨a,ha⟩, ENNReal.toReal_ofReal ha.1]

theorem halfScore_integral : (∫ x, halfScore x ∂prior) = 1/2 :=
  strict_integral (by norm_num)

theorem quarterMark_integral : (∫ x, quarterMark x ∂prior) = 1/4 :=
  strict_integral (by norm_num)

theorem quarter_total : (∫ x, halfScore x * quarterMark x ∂prior) = 1/4 := by
  refine (integral_congr_ae ?_).trans quarterMark_integral
  filter_upwards with x
  by_cases hx : rank x < 1/4
  · rw [halfScore,ite_eq_left (hx.trans (show (1:ℝ)/4 < 1/2 by norm_num)),one_mul]
  rw [quarterMark,ite_eq_right hx,mul_zero]

theorem quarter_posterior :
    (∫ x, halfScore x * quarterMark x ∂prior) / (∫ x, halfScore x ∂prior) = 1/2 := by
  rw [quarter_total,halfScore_integral]
  norm_num

variable {δ : ℝ}

theorem plateauTime_pos (hδ : 0 < δ) : 0 < plateauTime δ :=
  Real.log_pos ((one_lt_div hδ).mpr (by linarith))

theorem plateau_radius (hδ : 0 < δ) : r (plateauTime δ) = δ / (2 * (1+δ)) := by
  rw [r,plateauTime,Real.exp_neg,Real.exp_log (by positivity),inv_div]

private theorem radius_lt_half (hδ : 0 < δ) : r (plateauTime δ) < 1/2 := by
  rw [plateau_radius hδ, div_lt_iff₀ (by positivity)]
  linarith

theorem strict_remainder (s : ℝ) :
    (∫ x in {x | rank x < r s}, halfScore x ∂prior) = min (r s) (1/2) := by
  have hr : 0 < r s := Real.exp_pos _
  rw [← integral_indicator (measurableSet_lt measurable_rank measurable_const)]
  refine (integral_congr_ae ?_).trans (strict_integral
    ⟨le_min hr.le (by norm_num), (min_le_right _ _).trans (by norm_num)⟩)
  filter_upwards with x
  by_cases hx : rank x < r s <;> simp [indicator,halfScore,hx,lt_min_iff]

theorem plateau_gap (δ s : ℝ) :
    Menu.gapCentre prior rank halfScore δ s = (1+δ) * min (r s) (1/2) - δ / 2 := by
  have hr : 0 < r s := Real.exp_pos _
  rw [Menu.gapCentre, Menu.cutMean, mul_div_cancel₀ _ hr.ne', strict_remainder,
    halfScore_integral]
  ring

theorem plateau_remainder (hδ : 0 < δ) :
    (∫ x in {x | rank x < r (plateauTime δ)}, halfScore x ∂prior) = δ / (2 * (1+δ)) := by
  rw [strict_remainder, min_eq_left (radius_lt_half hδ).le, plateau_radius hδ]

theorem plateau_crossing (hδ : 0 < δ) :
    Menu.gapCentre prior rank halfScore δ (plateauTime δ) = 0 := by
  rw [plateau_gap, min_eq_left (radius_lt_half hδ).le, plateau_radius hδ]
  field_simp
  ring

theorem plateau_before (hδ : 0 < δ) {s : ℝ} (hs : s < plateauTime δ) :
    0 < Menu.gapCentre prior rank halfScore δ s := by
  rw [← plateau_crossing hδ, plateau_gap, plateau_gap, min_eq_left (radius_lt_half hδ).le]
  rw [sub_lt_sub_iff_right]
  exact (mul_lt_mul_of_pos_left
    (lt_min (Real.exp_lt_exp.mpr (neg_lt_neg hs)) (radius_lt_half hδ)) (by positivity))

theorem plateau_after (hδ : 0 < δ) {s : ℝ} (hs : plateauTime δ < s) :
    Menu.gapCentre prior rank halfScore δ s < 0 := by
  rw [← plateau_crossing hδ, plateau_gap, plateau_gap, min_eq_left (radius_lt_half hδ).le]
  rw [sub_lt_sub_iff_right]
  exact (mul_lt_mul_of_pos_left
    (lt_of_le_of_lt (min_le_left _ _) (Real.exp_lt_exp.mpr (neg_lt_neg hs))) (by positivity))

theorem plateau_one : plateauTime 1 = Real.log 4 ∧ r (plateauTime 1) = 1/4 := by
  rw [plateau_radius one_pos,plateauTime]
  norm_num

end ParticleReview.Shared.Square
