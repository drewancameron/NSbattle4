module

public import ParticleTwinPeaksCuts
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Spread of the physical coordinate across the twin-peak cuts

The feature is the physical coordinate clipped to the unit interval, so it
is the identity on the support of the prior. Under the unconditioned prior
its variance is 1/12. On the strict cut at score five only the higher peak
survives. The cut has mass 1/4 and conditional variance 1/192. The variance
changes by a factor of sixteen and the standard deviation by a factor of four.
All values are exact integrals against `unitDraw`. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.TwinPeaks

/-- The physical coordinate clipped to the unit interval. -/
def feature (x : ℝ) : ℝ := max 0 (min x 1)

theorem measurable_feature : Measurable feature :=
  measurable_const.max (measurable_id.min measurable_const)

theorem feature_nonneg (x : ℝ) : 0 ≤ feature x := le_max_left _ _

theorem feature_le_one (x : ℝ) : feature x ≤ 1 := max_le zero_le_one (min_le_right _ _)

theorem abs_feature_le (x : ℝ) : |feature x| ≤ 1 := by
  rw [abs_of_nonneg (feature_nonneg x)]
  exact feature_le_one x

theorem feature_of_mem {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : feature x = x := by
  rw [feature, min_eq_left hx.2, max_eq_right hx.1]

/-- Every power moment of the feature on a subinterval of the prior support. -/
theorem setIntegral_feature_pow {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (n : ℕ) :
    ∫ x in Ioo a b, feature x ^ n ∂unitDraw = (b ^ (n+1) - a ^ (n+1)) / (n+1) := by
  have hs : Ioo a b ⊆ Ioo 0 1 := Ioo_subset_Ioo ha hb
  have he : EqOn (fun x => feature x ^ n) (fun x => x ^ n) (Ioo a b) := fun x hx => by
    simp only
    rw [feature_of_mem ⟨ha.trans hx.1.le, hx.2.le.trans hb⟩]
  rw [unitDraw, Measure.restrict_restrict measurableSet_Ioo, inter_eq_self_of_subset_left hs,
    setIntegral_congr_fun measurableSet_Ioo he, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab, integral_pow]

theorem setIntegral_feature {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ x in Ioo a b, feature x ∂unitDraw = (b ^ 2 - a ^ 2) / 2 := by
  have h := setIntegral_feature_pow ha hab hb 1
  simp only [pow_one] at h
  rw [h]
  norm_num

theorem setIntegral_feature_sq {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ x in Ioo a b, feature x ^ 2 ∂unitDraw = (b ^ 3 - a ^ 3) / 3 := by
  rw [setIntegral_feature_pow ha hab hb 2]
  norm_num

/-! ## The unconditioned prior -/

private theorem restrict_support : unitDraw.restrict (Ioo 0 1) = unitDraw := by
  rw [unitDraw, Measure.restrict_restrict measurableSet_Ioo, inter_self]

theorem integral_feature : ∫ x, feature x ∂unitDraw = 1/2 := by
  rw [← restrict_support, setIntegral_feature le_rfl zero_le_one le_rfl]
  norm_num

theorem integral_feature_sq : ∫ x, feature x ^ 2 ∂unitDraw = 1/3 := by
  rw [← restrict_support, setIntegral_feature_sq le_rfl zero_le_one le_rfl]
  norm_num

/-- The prior variance of the feature. -/
theorem prior_variance :
    (∫ x, feature x ^ 2 ∂unitDraw) - (∫ x, feature x ∂unitDraw) ^ 2 = 1/12 := by
  rw [integral_feature, integral_feature_sq]
  norm_num

/-! ## Level three, the strict cut of full prior mass -/

private theorem restrict_three : unitDraw.restrict {x | 3 < score x} = unitDraw := by
  rw [cut_three, unitDraw, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_self_of_subset_right (Ioo_subset_Ioo (by norm_num) le_rfl)]

theorem cut_three_feature : ∫ x in {x | 3 < score x}, feature x ∂unitDraw = 1/2 := by
  rw [restrict_three, integral_feature]

theorem cut_three_feature_sq : ∫ x in {x | 3 < score x}, feature x ^ 2 ∂unitDraw = 1/3 := by
  rw [restrict_three, integral_feature_sq]

/-! ## Level four, two separated components of total mass 3/4 -/

private theorem integrableOn_feature_pow (s : Set ℝ) (n : ℕ) :
    IntegrableOn (fun x => feature x ^ n) s unitDraw :=
  Integrable.of_bound (measurable_feature.pow_const n).aestronglyMeasurable 1
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (abs_feature_le x))

private theorem disjoint_four : Disjoint (Ioo (0:ℝ) (1/2)) (Ioo (5/8) (7/8)) :=
  disjoint_left.mpr fun x hx hz => by linarith [hx.2, hz.1]

theorem cut_four_feature : ∫ x in {x | 4 < score x}, feature x ∂unitDraw = 5/16 := by
  have hl := integrableOn_feature_pow (Ioo (0:ℝ) (1/2)) 1
  have hr := integrableOn_feature_pow (Ioo (5/8:ℝ) (7/8)) 1
  simp only [pow_one] at hl hr
  rw [cut_four, setIntegral_union disjoint_four measurableSet_Ioo hl hr,
    setIntegral_feature le_rfl (by norm_num) (by norm_num),
    setIntegral_feature (by norm_num) (by norm_num) (by norm_num)]
  norm_num

theorem cut_four_feature_sq :
    ∫ x in {x | 4 < score x}, feature x ^ 2 ∂unitDraw = 47/256 := by
  rw [cut_four, setIntegral_union disjoint_four measurableSet_Ioo
      (integrableOn_feature_pow _ 2) (integrableOn_feature_pow _ 2),
    setIntegral_feature_sq le_rfl (by norm_num) (by norm_num),
    setIntegral_feature_sq (by norm_num) (by norm_num) (by norm_num)]
  norm_num

theorem cut_four_mean :
    (∫ x in {x | 4 < score x}, feature x ∂unitDraw) /
      RandomRank.above unitDraw score 4 = 5/12 := by
  rw [cut_four_feature, above_four]
  norm_num

theorem cut_four_second :
    (∫ x in {x | 4 < score x}, feature x ^ 2 ∂unitDraw) /
      RandomRank.above unitDraw score 4 = 47/192 := by
  rw [cut_four_feature_sq, above_four]
  norm_num

/-- With both peaks present the conditional variance is 41/576. -/
theorem cut_four_variance :
    (∫ x in {x | 4 < score x}, feature x ^ 2 ∂unitDraw) /
        RandomRank.above unitDraw score 4 -
      ((∫ x in {x | 4 < score x}, feature x ∂unitDraw) /
        RandomRank.above unitDraw score 4) ^ 2 = 41/576 := by
  rw [cut_four_mean, cut_four_second]
  norm_num

/-! ## Level five, the higher peak alone with mass 1/4 -/

theorem cut_five_feature : ∫ x in {x | 5 < score x}, feature x ∂unitDraw = 1/16 := by
  rw [cut_five, setIntegral_feature (by norm_num) (by norm_num) (by norm_num)]
  norm_num

theorem cut_five_feature_sq :
    ∫ x in {x | 5 < score x}, feature x ^ 2 ∂unitDraw = 13/768 := by
  rw [cut_five, setIntegral_feature_sq (by norm_num) (by norm_num) (by norm_num)]
  norm_num

theorem cut_five_mean :
    (∫ x in {x | 5 < score x}, feature x ∂unitDraw) /
      RandomRank.above unitDraw score 5 = 1/4 := by
  rw [cut_five_feature, above_five]
  norm_num

theorem cut_five_second :
    (∫ x in {x | 5 < score x}, feature x ^ 2 ∂unitDraw) /
      RandomRank.above unitDraw score 5 = 13/192 := by
  rw [cut_five_feature_sq, above_five]
  norm_num

/-- The conditional variance of the feature on the strict cut at five. -/
theorem cut_five_variance :
    (∫ x in {x | 5 < score x}, feature x ^ 2 ∂unitDraw) /
        RandomRank.above unitDraw score 5 -
      ((∫ x in {x | 5 < score x}, feature x ∂unitDraw) /
        RandomRank.above unitDraw score 5) ^ 2 = 1/192 := by
  rw [cut_five_mean, cut_five_second]
  norm_num

/-- The spread fitted in the physical coordinate shrinks by exactly sixteen
between the unconditioned prior and the surviving higher peak. -/
theorem variance_switch :
    (∫ x, feature x ^ 2 ∂unitDraw) - (∫ x, feature x ∂unitDraw) ^ 2 =
      16 * ((∫ x in {x | 5 < score x}, feature x ^ 2 ∂unitDraw) /
          RandomRank.above unitDraw score 5 -
        ((∫ x in {x | 5 < score x}, feature x ∂unitDraw) /
          RandomRank.above unitDraw score 5) ^ 2) := by
  rw [prior_variance, cut_five_variance]
  norm_num

end ParticleReview.TwinPeaks
end
