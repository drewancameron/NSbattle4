module

public import ParticleSliceStage
public import ParticleSliceSampler
public import ParticleSliceInvariant

/-! # The common value of a resetting sequence

Each stage preserves the unnormalised strict restriction. If the list
returns the same expectation at all eligible seeds, integration identifies
that value even at seeds on the boundary of the cut.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
namespace ParticleReview.Slice

variable {X : Type} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
    {l : List (Stage π)} {z f : X → ℝ} {a B : ℝ}

theorem applyList_invariant (hz : Measurable z) (a : ℝ) (l : List (Stage π))
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) :
    (∫ x in {x | z x < a}, applyList z a l f x ∂π) =
      ∫ x in {x | z x < a}, f x ∂π := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    have ht := properties hz a l hf hb
    exact (strict_invariant (s.reversible a) hz ht.1 ht.2 a).trans ih

theorem Resets.value (h : Resets z a l) (hz : Measurable z) (hu : π.map z = unitDraw)
    (ha : 0 < a) (ha1 : a ≤ 1) (hf : Measurable f) (hb : ∀ x, |f x| ≤ B)
    {x : X} (hx : z x ≤ a) :
    applyList z a l f x = ∫ y, f y ∂Slice.exact π z a x := by
  obtain ⟨v,hv⟩ := h hf hb
  have hm : π {y | z y < a} = ENNReal.ofReal a := by
    change π (z ⁻¹' Iio a) = _
    rw [← Measure.map_apply hz measurableSet_Iio, hu, Mix.coin_true ⟨a,ha.le,ha1⟩]
  have hp : π {y | z y < a} ≠ 0 := hm.trans_ne (ENNReal.ofReal_pos.mpr ha).ne'
  have he : (∫ y in {y | z y < a}, applyList z a l f y ∂π) =
      ∫ _y in {y | z y < a}, v ∂π :=
    setIntegral_congr_fun (measurableSet_lt hz measurable_const) fun y hy =>
      hv y (le_of_lt hy)
  rw [hv x hx, exact_pos hp, ProbabilityTheory.cond, integral_smul_measure,
    ← applyList_invariant hz a l hf hb, he, setIntegral_const, measureReal_def,
    hm, ENNReal.toReal_inv, ENNReal.toReal_ofReal ha.le, smul_eq_mul, smul_eq_mul,
    inv_mul_cancel_left₀ ha.ne']

end ParticleReview.Slice
