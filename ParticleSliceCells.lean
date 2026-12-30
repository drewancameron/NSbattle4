module

public import ParticleMixDraw
public import Mathlib.Probability.ConditionalProbability

/-! # Adjacent rank cells of equal prior mass

The boundary at c belongs to the upper cell. Its far endpoint at 2c
also belongs to that cell, even when 2c is one. No assumption on ranks
outside the prior support is needed.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
namespace ParticleReview.Slice

variable {X : Type}

def C (z : X → ℝ) (c : ℝ) := {x | z x < c}
def U (z : X → ℝ) (c : ℝ) := {x | c ≤ z x ∧ z x ≤ 2*c}

variable [MeasurableSpace X] {z : X → ℝ} {c : ℝ}
    (π : Measure X) (hz : Measurable z) (h : π.map z = unitDraw)
    (hc : 0 < c) (hu : c ≤ 1/2)

include hz in
theorem measurable_C (c : ℝ) : MeasurableSet (C z c) :=
  measurableSet_lt hz measurable_const

include hz in
theorem measurable_U (c : ℝ) : MeasurableSet (U z c) :=
  (measurableSet_le measurable_const hz).inter (measurableSet_le hz measurable_const)

include hz h hc hu in
theorem mass_C : π.real (C z c) = c := by
  change (π (z ⁻¹' Iio c)).toReal = _
  rw [← Measure.map_apply hz measurableSet_Iio, h,
    Mix.coin_true ⟨c,hc.le,by linarith⟩, ENNReal.toReal_ofReal hc.le]

include hz h hc hu in
theorem mass_U : π.real (U z c) = c := by
  change (π (z ⁻¹' Icc c (2*c))).toReal = _
  have he : unitDraw = volume.restrict (Icc (0:ℝ) 1) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  rw [← Measure.map_apply hz measurableSet_Icc, h, he,
    Measure.restrict_apply measurableSet_Icc, inter_eq_self_of_subset_left
      (Icc_subset_Icc hc.le (by linarith)), Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith)]
  ring

/-- Exchange the two cells by drawing from the opposite conditional prior. -/
def swap (_h : π.map z = unitDraw) (_hc : 0 < c) (_hu : c ≤ 1/2) : Kernel X X where
  toFun x := if z x < c then π[|U z c] else if z x ≤ 2*c then π[|C z c] else Measure.dirac x
  measurable' := Measurable.ite (measurableSet_lt hz measurable_const) measurable_const
    (Measurable.ite (measurableSet_le hz measurable_const) measurable_const Measure.measurable_dirac)

/-- Redraw within the lower cell and keep every other seed. -/
def inner (_h : π.map z = unitDraw) (_hc : 0 < c) (_hu : c ≤ 1/2) : Kernel X X where
  toFun x := if z x < c then π[|C z c] else Measure.dirac x
  measurable' := Measurable.ite (measurableSet_lt hz measurable_const) measurable_const Measure.measurable_dirac

theorem swap_apply (x : X) : swap π hz h hc hu x =
    if z x < c then π[|U z c] else if z x ≤ 2*c then π[|C z c] else Measure.dirac x := rfl

theorem inner_apply (x : X) : inner π hz h hc hu x =
    if z x < c then π[|C z c] else Measure.dirac x := rfl

end ParticleReview.Slice
