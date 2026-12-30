module

public import ParticleSliceRepresentation

/-! # A uniform lower bound on positive-score births

The exact redraw at a positive cut always has positive rank almost
surely. When the positive scores occupy the lowest q ranks, every
positive cut gives at least probability q of drawing a positive score.
The seed and the upper endpoint of the cut are unrestricted. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
namespace ParticleReview.Slice

variable {X : Type} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
    {z L : X → ℝ} {q a : ℝ}

omit [IsProbabilityMeasure π] in
theorem rank_pos (hz : Measurable z) (hu : π.map z = unitDraw) :
    ∀ᵐ x ∂π, 0 < z x := by
  have hm : MeasurePreserving z π unitDraw := ⟨hz,hu⟩
  have h : ∀ᵐ r ∂unitDraw, r ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  exact (hm.quasiMeasurePreserving.ae h).mono fun _ hr => hr.1

omit [IsProbabilityMeasure π] in
private theorem lower_mass (hz : Measurable z) (hu : π.map z = unitDraw)
    (ha : 0 < a) (ha1 : a ≤ 1) : π.real {y | z y < a} = a := by
  change π.real (z ⁻¹' Iio a) = _
  rw [measureReal_def, ← Measure.map_apply hz measurableSet_Iio, hu,
    Mix.coin_true ⟨a,ha.le,ha1⟩, ENNReal.toReal_ofReal ha.le]

private theorem positive_cut (hz : Measurable z) (hu : π.map z = unitDraw)
    (ha : 0 < a) : 0 < π.real {y | z y < a} := by
  have hp : 0 < min a 1 := lt_min ha zero_lt_one
  have hm := lower_mass hz hu hp (min_le_right a 1)
  exact (hp.trans_eq hm.symm).trans_le (measureReal_mono fun _ h =>
    lt_of_lt_of_le h (min_le_left a (1:ℝ)))

theorem exact_rank_pos (hz : Measurable z) (hu : π.map z = unitDraw)
    (ha : 0 < a) (x : X) : ∀ᵐ y ∂Slice.exact π z a x, 0 < z y := by
  have hp := ENNReal.ofReal_pos.mpr (positive_cut hz hu ha)
  rw [ofReal_measureReal] at hp
  rw [exact_pos hp.ne']
  exact (rank_pos hz hu).filter_mono (Measure.AbsolutelyContinuous.ae_le cond_absolutelyContinuous)

theorem exact_drift (hz : Measurable z) (hu : π.map z = unitDraw)
    (hL : Measurable L) (hq : 0 < q) (hq1 : q ≤ 1)
    (hs : ∀ᵐ x ∂π, 0 < L x ↔ z x < q) (ha : 0 < a) (x : X) :
    q ≤ ∫ y, if 0 < L y then (1:ℝ) else 0 ∂Slice.exact π z a x := by
  have hp := positive_cut hz hu ha
  have hn := ENNReal.ofReal_pos.mpr hp
  rw [ofReal_measureReal] at hn
  have he : {y | z y < a} ∩ {y | 0 < L y} =ᵐ[π] {y | z y < min a q} := by
    filter_upwards [hs] with y hy
    exact propext (show z y < a ∧ 0 < L y ↔ z y < min a q by rw [hy,lt_min_iff])
  have hi : (∫ y, if 0 < L y then (1:ℝ) else 0 ∂Slice.exact π z a x) =
      (Slice.exact π z a x).real {y | 0 < L y} :=
    integral_indicator_one (measurableSet_lt measurable_const hL)
  rw [hi,exact_pos hn.ne',measureReal_def,cond_apply (measurableSet_lt hz measurable_const),
    measure_congr he,ENNReal.toReal_mul,ENNReal.toReal_inv,← div_eq_inv_mul]
  change q ≤ π.real {y | z y < min a q} / π.real {y | z y < a}
  rw [le_div_iff₀ hp]
  rcases le_total a q with h|h
  · rw [min_eq_left h]
    exact mul_le_of_le_one_left hp.le hq1
  · rw [min_eq_right h,lower_mass hz hu hq hq1]
    exact mul_le_of_le_one_right hq.le measureReal_le_one

end ParticleReview.Slice
