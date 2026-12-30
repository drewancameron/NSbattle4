module

public import ParticleSliceQuantile
public import ParticlePoolPlateau

/-! # Two sections with different rank laws and flat intervals

The two flags return the two numbers y and 1-y in some order. Below
y = 3/4, flag zero takes the smaller number. Above that threshold it
takes y. Thus the marginal law is uniform while both flags have access
to arbitrarily low ranks and each conditional law has a gap. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Set
namespace ParticleReview.Slice.Example

abbrev ν := uniformFinite (Fin 2)

theorem full (i : Fin 2) : ν {i} ≠ 0 := by
  rw [Pool.Binary.flag_mass]
  positivity

def z (p : Fin 2 × ℝ) : ℝ :=
  if p.2 < 3/4 then
    if p.1 = 0 then min p.2 (1-p.2) else max p.2 (1-p.2)
  else if p.1 = 0 then p.2 else 1-p.2

theorem measurable_z : Measurable z := by
  refine Measurable.ite (measurableSet_lt measurable_snd measurable_const)
    (Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
      (by fun_prop) (by fun_prop))
    (Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
      measurable_snd (by fun_prop))

private theorem flip_law : MeasurePreserving (fun x : ℝ => 1-x) unitDraw unitDraw := by
  have hf : Measurable (fun x : ℝ => 1-x) := by fun_prop
  have hu : (fun x : ℝ => 1-x) ⁻¹' Ioo 0 1 = Ioo 0 1 := by
    ext x
    simp only [mem_preimage,mem_Ioo]
    constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith
  have he := Measure.restrict_map (μ := volume) hf (measurableSet_Ioo (a := 0) (b := 1))
  rw [hu, (volume.measurePreserving_sub_left 1).map_eq] at he
  exact ⟨hf,he.symm⟩

private theorem pair (f : ℝ → ℝ) (y : ℝ) :
    (∫ i, f (z (i,y)) ∂ν) = (f y + f (1-y)) / 2 := by
  rw [integral_fintype (.of_finite (f := fun i => f (z (i,y)))), Fin.sum_univ_two]
  simp only [measureReal_def, ν, Pool.Binary.flag_mass, ENNReal.toReal_ofReal
    (by norm_num : (0:ℝ) ≤ 1/2), smul_eq_mul]
  by_cases h : y < 3/4
  · rcases le_total y (1-y) with hy|hy
    · simp [z,h,min_eq_left hy,max_eq_right hy]; ring
    · simp [z,h,min_eq_right hy,max_eq_left hy]; ring
  · simp [z,h]; ring

theorem uniform : (ν.prod unitDraw).map z = unitDraw := by
  ext A hA
  rw [Measure.map_apply measurable_z hA]
  let f := A.indicator (1 : ℝ → ℝ)
  have hi : Integrable (fun p => f (z p)) (ν.prod unitDraw) :=
    (integrable_const (1:ℝ)).indicator (measurable_z hA)
  have hf : Integrable f unitDraw := (integrable_const (1:ℝ)).indicator hA
  have hg : Integrable (fun y => f (1-y)) unitDraw :=
    flip_law.integrable_comp_of_integrable hf
  have he : (∫ y, f (1-y) ∂unitDraw) = ∫ y, f y ∂unitDraw := by
    have hm : Measurable f := measurable_const.indicator hA
    exact (integral_map flip_law.measurable.aemeasurable hm.aestronglyMeasurable).symm.trans
      (by rw [flip_law.map_eq])
  have hk : (∫ p, f (z p) ∂ν.prod unitDraw) = ∫ y, f y ∂unitDraw := by
    rw [integral_prod_symm _ hi]
    simp_rw [pair f]
    rw [integral_div,integral_add hf hg,he]
    ring
  change (∫ p, (z ⁻¹' A).indicator (1 : Fin 2 × ℝ → ℝ) p ∂ν.prod unitDraw) =
    ∫ y, A.indicator (1 : ℝ → ℝ) y ∂unitDraw at hk
  rw [integral_indicator_one (measurable_z hA), integral_indicator_one hA] at hk
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hk

theorem positive (i : Fin 2) (b : ℝ) (hb : 0 < b) :
    0 < cdf unitDraw (fun y => z (i,y)) b := by
  let t := min b (1/4)
  have ht : 0 < t := lt_min hb (by norm_num)
  have hU : 0 < unitDraw.real (Iio t) := by
    rw [measureReal_def, Mix.coin_true ⟨t,ht.le,(min_le_right _ _).trans (by norm_num)⟩,
      ENNReal.toReal_ofReal ht.le]
    exact ht
  fin_cases i
  · refine hU.trans_le (measureReal_mono ?_)
    intro y hy
    obtain ⟨hyb,hyq⟩ := lt_min_iff.mp (show y < min b (1/4) from hy)
    change z (0,y) < b
    simp [z,show y < 3/4 by linarith,hyb]
  · have he : unitDraw.real ((fun x : ℝ => 1-x) ⁻¹' Iio t) = unitDraw.real (Iio t) :=
      congrArg ENNReal.toReal (flip_law.measure_preimage measurableSet_Iio.nullMeasurableSet)
    rw [← he] at hU
    refine hU.trans_le (measureReal_mono ?_)
    intro y hy
    obtain ⟨hyb,hyq⟩ := lt_min_iff.mp (show 1-y < min b (1/4) from hy)
    change z (1,y) < b
    simp [z,show ¬ y < 3/4 by linarith,hyb]

private theorem three_quarters : unitDraw.real (Iio (3/4)) = 3/4 := by
  rw [measureReal_def, Mix.coin_true ⟨3/4,by norm_num,by norm_num⟩,
    ENNReal.toReal_ofReal (by norm_num)]

theorem flat {b : ℝ} (hb : b ∈ Icc (1/2 : ℝ) (3/4)) :
    cdf unitDraw (fun y => z (0,y)) b = 3/4 := by
  have : NullSingletonClass unitDraw := by unfold unitDraw; infer_instance
  have hn : ∀ᵐ y ∂unitDraw, y ≠ 1/2 := measure_eq_zero_iff_ae_notMem.mp (measure_singleton _)
  refine (measureReal_congr ?_).trans three_quarters
  filter_upwards [hn] with y hy
  apply propext
  change z (0,y) < b ↔ y < 3/4
  rcases hb with ⟨hl,hu⟩
  by_cases h : y < 3/4
  · have he : min y (1-y) < b := by
      rcases lt_or_gt_of_ne hy with h'|h'
      · exact min_lt_iff.mpr (.inl (h'.trans_le hl))
      · exact min_lt_iff.mpr (.inr (by linarith))
    simp [z,h,he]
  · simp [z,h,not_lt.mpr (hu.trans (le_of_not_gt h))]

theorem flat_one {b : ℝ} (hb : b ∈ Icc (1/4 : ℝ) (1/2)) :
    cdf unitDraw (fun y => z (1,y)) b = 1/4 := by
  have : NullSingletonClass unitDraw := by unfold unitDraw; infer_instance
  have hn : ∀ᵐ y ∂unitDraw, y ≠ 3/4 := measure_eq_zero_iff_ae_notMem.mp (measure_singleton _)
  have hc : unitDraw.real (Iio (3/4))ᶜ = 1/4 := by
    rw [probReal_compl_eq_one_sub measurableSet_Iio,three_quarters]
    norm_num
  refine (measureReal_congr ?_).trans hc
  filter_upwards [hn] with y hy
  apply propext
  change z (1,y) < b ↔ ¬ y < 3/4
  rcases hb with ⟨hl,hu⟩
  rcases lt_or_gt_of_ne hy with h|h
  · have he : ¬ max y (1-y) < b := by
      rw [max_lt_iff]
      rintro ⟨ha,hb⟩
      linarith
    simp [z,h,he]
  · simp [z,h.not_gt,show 1-y < b by linarith]

theorem half_zero : cdf unitDraw (fun y => z (0,y)) (1/2) = 3/4 :=
  flat (by constructor <;> norm_num)

theorem half_one : cdf unitDraw (fun y => z (1,y)) (1/2) = 1/4 :=
  flat_one (by constructor <;> norm_num)

theorem distinct : cdf unitDraw (fun y => z (1,y)) (1/2) <
    cdf unitDraw (fun y => z (0,y)) (1/2) := by
  rw [half_one,half_zero]
  norm_num

end ParticleReview.Slice.Example
