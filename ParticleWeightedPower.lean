module

public import ParticleIntrinsicRank
public import ParticleIntrinsicTail

/-! # Fractional powers under the increasing Lomax score

The reciprocal rank has a uniform law. Integrating its negative powers
bounds the moments of the position. The increasing score is at least
one half beyond position one, so it leaves the square-integrability
threshold unchanged. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NestedSampling
namespace ParticleReview.Intrinsic

variable {Y : Type*} {γ : ℝ}

def power (γ : ℝ) (x : ℝ × Y) : ℝ := position x ^ γ

theorem power_nonneg (γ : ℝ) (x : ℝ × Y) : 0 ≤ power γ x :=
  Real.rpow_nonneg (le_max_left _ _) _

private theorem half_le_up {x : ℝ × Y} (hx : 1 ≤ position x) : 1/2 ≤ up x := by
  have h : down x ≤ 1/2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith : 2 ≤ 1 + position x)
  unfold up
  linarith

variable [MeasurableSpace Y]

theorem measurable_power (γ : ℝ) : Measurable (power (Y := Y) γ) :=
  measurable_position.pow_const γ

variable (ν : Measure Y) [IsProbabilityMeasure ν]

theorem power_integrable (hγ : γ ∈ Ico (0:ℝ) 1) :
    Integrable (power γ) (prior ν) := by
  have hi : Integrable (fun a : ℝ => a ^ (-γ)) ((prior ν).map down) := by
    rw [down_map]
    exact (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
      (neg_lt_neg hγ.2)
  have h := (integrable_map_measure (measurable_id.pow_const (-γ)).aestronglyMeasurable
    measurable_down.aemeasurable).mp hi
  refine h.mono' (measurable_power γ).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  change ‖power γ x‖ ≤ down x ^ (-γ)
  rw [Real.norm_eq_abs,abs_of_nonneg (power_nonneg γ x),Real.rpow_neg (down_mem x).1.le,
    ← Real.inv_rpow (down_mem x).1.le,down,one_div,inv_inv]
  exact Real.rpow_le_rpow (le_max_left _ _) (le_add_of_nonneg_left zero_le_one) hγ.1

theorem power_moments (hγ : γ ∈ Ioo (0:ℝ) (1/2)) :
    Integrable (power γ) (prior ν) ∧
    Integrable (fun x => power γ x ^ 2) (prior ν) := by
  refine ⟨power_integrable ν ⟨hγ.1.le,by linarith [hγ.2]⟩,?_⟩
  have hi := power_integrable ν (γ := γ * (2:ℕ))
    ⟨by have := hγ.1; positivity, by norm_num; linarith [hγ.2]⟩
  exact hi.congr (ae_of_all _ fun x =>
    Real.rpow_mul_natCast (show 0 ≤ position x from le_max_left _ _) γ 2)

theorem weighted_power_moments (hγ : γ ∈ Ioo (0:ℝ) (1/2)) :
    Integrable (fun x => up x * power γ x) (prior ν) ∧
    Integrable (fun x => (up x * power γ x) ^ 2) (prior ν) := by
  obtain ⟨hi,hs⟩ := power_moments ν hγ
  have h (x : ℝ × Y) : ‖up x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (up_mem x).1]
    exact (up_mem x).2.le
  refine ⟨hi.bdd_mul measurable_up.aestronglyMeasurable (ae_of_all _ h),?_⟩
  simp_rw [mul_pow]
  refine hs.bdd_mul (measurable_up.pow_const 2).aestronglyMeasurable
    (c := 1) (ae_of_all _ fun x => ?_)
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (h x)

theorem weighted_power_radial (hγ : γ ∈ Ioo (0:ℝ) (1/2)) :
    Integrable (fun t : ℝ => (1 - 1 / (1 + max 0 t)) * (max 0 t) ^ γ) radial ∧
    Integrable (fun t : ℝ => ((1 - 1 / (1 + max 0 t)) * (max 0 t) ^ γ)^2) radial := by
  have hm : Measurable (fun t : ℝ => (1 - 1 / (1 + max 0 t)) * (max 0 t) ^ γ) :=
    (measurable_const.sub (measurable_const.div
        (measurable_const.add (measurable_const.max measurable_id)))).mul
      ((measurable_const.max measurable_id).pow_const γ)
  have he : (prior radial).map Prod.fst = radial := measurePreserving_fst.map_eq
  obtain ⟨hi,hs⟩ := weighted_power_moments radial hγ
  rw [← he,integrable_map_measure hm.aestronglyMeasurable measurable_fst.aemeasurable,
    integrable_map_measure (hm.pow_const 2).aestronglyMeasurable measurable_fst.aemeasurable]
  exact ⟨hi,hs⟩

/-- Every positive power gives a genuinely unbounded numerator mark,
including powers small enough to have a finite second moment. -/
theorem weighted_power_tail (hγ : 0 < γ) (B : ℝ) :
    0 < (prior ν) {x | B < up x * power γ x} := by
  obtain ⟨b,hb,hl⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((tendsto_rpow_atTop hγ).eventually_gt_atTop (2 * B))).exists
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  have hp : 0 < (prior ν).real {x | b < x.1} := by
    rw [show (prior ν).real {x | b < x.1} = _ from lomax_tail ν hb0]
    positivity
  refine (ENNReal.toReal_pos_iff.mp hp).1.trans_le (measure_mono ?_)
  intro x hx
  have hx' : b ≤ position x := (le_of_lt hx).trans (le_max_right _ _)
  have hle : 2 * B < power γ x := hl.trans_le (Real.rpow_le_rpow hb0 hx' hγ.le)
  exact lt_of_lt_of_le (by linarith : B < 1/2 * power γ x)
    (mul_le_mul_of_nonneg_right (half_le_up (hb.trans hx')) (power_nonneg _ _))

/-- The endpoint fails too. This is a threshold for the prior second
moment of the weighted mark, with no assertion about a limit law above it. -/
theorem weighted_power_sq_iff (hγ : 0 < γ) :
    Integrable (fun x => (up x * power γ x) ^ 2) (prior ν) ↔ γ < 1/2 := by
  refine ⟨fun hi => ?_,fun h => (weighted_power_moments ν ⟨hγ,h⟩).2⟩
  by_contra! h
  apply lomax_not_integrable ν
  refine ((integrable_const (1:ℝ)).add (hi.const_mul 4)).mono'
    measurable_position.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  change ‖position x‖ ≤ 1 + 4 * (up x * power γ x) ^ 2
  rw [Real.norm_of_nonneg (show 0 ≤ position x from le_max_left _ _)]
  rcases le_total (position x) 1 with hx | hx
  · exact hx.trans (le_add_of_nonneg_right (by positivity))
  have hle : position x ≤ power γ x ^ 2 := by
    rw [power,← Real.rpow_mul_natCast (zero_le_one.trans hx) γ 2]
    exact (Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hx
      (by norm_num; linarith))
  have hb : 1/2 * power γ x ≤ up x * power γ x :=
    mul_le_mul_of_nonneg_right (half_le_up hx) (power_nonneg _ _)
  have hs := pow_le_pow_left₀ (mul_nonneg (by norm_num) (power_nonneg γ x)) hb 2
  linarith

end ParticleReview.Intrinsic
