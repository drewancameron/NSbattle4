module

public import ParticleSlicePrior

/-! # Strict mass and exact laws for independent and retained proposals -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
namespace ParticleReview.Growing

variable {X W : Type} [MeasurableSpace X] [MeasurableSpace W]
    {π : Measure X} {z : X → ℝ} {w : W × X → ℝ}

/-- Conditioning under a measurable map also commutes with the fallback
to the seed when the strict cut has zero probability. -/
theorem exact_map {f : X → W} {v : W → ℝ} (hf : Measurable f) (hv : Measurable v)
    (π : Measure X) (a : ℝ) (x : X) :
    (Slice.exact π (v ∘ f) a x).map f = Slice.exact (π.map f) v a (f x) := by
  ext B hB
  have hA := measurableSet_lt hv (measurable_const (a := a))
  rw [Measure.map_apply hf hB,Slice.exact_apply π (hv.comp hf) _ _ (hf hB),
    Slice.exact_apply _ hv _ _ hB,Measure.map_apply hf hA,Measure.map_apply hf (hA.inter hB)]
  have h : (f ⁻¹' B).indicator (1 : X → ENNReal) x = B.indicator (1 : W → ENNReal) (f x) := by
    by_cases hx : f x ∈ B
    · rw [indicator_of_mem (show x ∈ f ⁻¹' B from hx),indicator_of_mem hx]
      rfl
    rw [indicator_of_notMem (show x ∉ f ⁻¹' B from hx),indicator_of_notMem hx]
  rw [h]
  rfl

variable [IsProbabilityMeasure π]

theorem exact_retained (π : Measure X) [IsProbabilityMeasure π] (hw : Measurable w)
    (a : ℝ) (x : W × X) :
    (Slice.exact π (fun y => w (x.1,y)) a x.2).map (Prod.mk x.1) =
      Slice.exact (Menu.redrawSnd π x) w a x := by
  rw [← Pool.replace_law]
  exact exact_map (f := Prod.mk x.1) measurable_prodMk_left hw π a x.2

omit [IsProbabilityMeasure π] in
theorem full_mass (hz : Measurable z) (hu : π.map z = unitDraw) {c : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) : Pool.mass π z c = c := by
  have he : Pool.mass π z c = π.real {x | z x < c} :=
    integral_indicator_one (measurableSet_lt hz measurable_const)
  rw [he]
  change π.real (z ⁻¹' Iio c) = _
  rw [measureReal_def, ← Measure.map_apply hz measurableSet_Iio, hu,
    Mix.coin_true ⟨c,hc.le,hc1⟩, ENNReal.toReal_ofReal hc.le]

theorem retained_mass (π : Measure X) [IsProbabilityMeasure π] (hw : Measurable w)
    (c : ℝ) (x : W × X) :
    Pool.mass (Menu.redrawSnd π x) w c = Slice.cdf π (fun y => w (x.1,y)) c := by
  rw [Pool.redraw_mass π hw]
  exact integral_indicator_one (measurableSet_lt (hw.comp measurable_prodMk_left) measurable_const)

theorem retained_floor [Fintype W] [Nonempty W] (hw : Measurable w)
    (hp : ∀ i b, 0 < b → 0 < Slice.cdf π (fun y => w (i,y)) b)
    (c : ℝ) (hc : 0 < c) :
    ∃ b : ℝ, 0 < b ∧ ∀ x : W × X, b ≤ Pool.mass (Menu.redrawSnd π x) w c := by
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ
    (fun i => Slice.cdf π (fun y => w (i,y)) c) Finset.univ_nonempty
  refine ⟨_,hp i c hc,fun x => ?_⟩
  rw [retained_mass π hw]
  exact hi x.1 (Finset.mem_univ _)

end ParticleReview.Growing
