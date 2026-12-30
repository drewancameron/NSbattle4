module

public import ParticleSharedFlag
public import ParticleSharedDriftEndpoint

/-! # A 3/8 lower bound on the averaged positive section mass

At a seed of flag zero this probability is 5/8. At flag one it is 3/8.
The estimate controls the wait for a positive deletion. The later strict
hit needs only almost sure finiteness. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
open scoped ENNReal
namespace ParticleReview.Shared.Flag
open Slice.Example

theorem score_pos (y : Fin 2 × ℝ) : 0 < score y ↔ z y < 1/2 := by
  unfold score
  split <;> simp_all

theorem order (y v : Fin 2 × ℝ) (hy : 0 < score y) (hv : ¬ 0 < score v) : z y < z v :=
  ((score_pos y).mp hy).trans_le (le_of_not_gt (mt (score_pos v).mpr hv))

theorem averaged_mass (x : Fin 2 × ℝ) :
    (∫ w, (Q w).real {y | 0 < score y} ∂D x) = if x.1 = 0 then 5/8 else 3/8 := by
  have hs : {y | 0 < score y} = {y | z y < 1/2} := Set.ext score_pos
  have hB := measurableSet_lt measurable_z (measurable_const (a := (1:ℝ)/2))
  let f := fun w => (Q w).real {y | z y < 1/2}
  have hf : Measurable f := (Q.measurable_coe hB).ennreal_toReal
  have hi (w : Aux) : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac w) :=
    (Integrable.of_bound (μ := Measure.dirac w) hf.aestronglyMeasurable 1
      (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f w from measureReal_nonneg)]
        exact measureReal_le_one)).smul_measure (by simp)
  have hu : f (Sum.inl ()) = 1/2 := by
    change prior.real (z ⁻¹' Iio (1/2)) = _
    rw [measureReal_def, ← Measure.map_apply measurable_z measurableSet_Iio, prior, uniform,
      Mix.coin_true ⟨1/2,by norm_num,by norm_num⟩,ENNReal.toReal_ofReal (by norm_num)]
  have hh (i : Fin 2) : f (Sum.inr i) = Slice.cdf unitDraw (fun y => z (i,y)) (1/2) := by
    unfold f
    rw [Q_inr,measureReal_def,Measure.map_apply measurable_prodMk_left hB]
    rfl
  rw [hs]
  change (∫ w, f w ∂D x) = _
  rw [D_eq,integral_add_measure (hi _) (hi _), integral_smul_measure,integral_smul_measure,
    integral_dirac' _ _ hf.stronglyMeasurable,integral_dirac' _ _ hf.stronglyMeasurable,
    hu,hh, ENNReal.toReal_inv,ENNReal.toReal_ofNat,smul_eq_mul,smul_eq_mul]
  rcases x with ⟨i,y⟩
  fin_cases i <;> norm_num [half_zero,half_one]

theorem lower (x : Fin 2 × ℝ) : 3/8 ≤ ∫ w, (Q w).real {y | 0 < score y} ∂D x := by
  rw [averaged_mass]
  split <;> norm_num

theorem reaches (S : Draws D Q z unitDraw unitDraw) :
    Slice.Reaches prior (unitDraw.prod unitDraw) z score (exactDraw S.d S.G) (3/8) :=
  section_reaches_order measurable_z measurable_score
    (fun x => by unfold score; split <;> norm_num)
    ⟨1,fun x => by unfold score; split <;> norm_num⟩ (measurable_exactDraw S.md S.mG)
    (fun a x _ _ hf hb => exactDraw_law measurable_z S.md S.aux S.mG S.redraw a x hf hb)
    order (by norm_num) lower

theorem pool_reaches (S : Draws D Q z unitDraw unitDraw) {m : ℕ} (hm : 0 < m) :
    Slice.Reaches prior (unitDraw.prod (Pool.blockLaw unitDraw m)) z score
      (Pool.auxiliary m z S.d S.g) (m * (3/8) / (m+1)) :=
  auxiliary_reaches_order hm measurable_z measurable_score
    (fun x => by unfold score; split <;> norm_num)
    ⟨1,fun x => by unfold score; split <;> norm_num⟩ S.md S.aux S.mg S.point
    order (by norm_num) lower

end ParticleReview.Shared.Flag
