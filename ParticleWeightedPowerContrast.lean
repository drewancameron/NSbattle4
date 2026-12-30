module

public import ParticleWeightedPower

/-! # The increasing-score posterior contrast

Subtracting any finite centre changes the weighted power by a bounded
function. In particular, choosing the posterior mean as centre preserves
both essential unboundedness and the prior second-moment threshold.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace ParticleReview.Intrinsic

variable {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    {γ : ℝ}

theorem weighted_power_contrast_tail (hγ : 0 < γ) (c B : ℝ) :
    0 < (prior ν) {x | B < up x * (power γ x - c)} := by
  refine (weighted_power_tail ν hγ (B + |c|)).trans_le (measure_mono ?_)
  intro x hx
  have h : up x * c ≤ |c| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (up_mem x).1).trans
      (mul_le_of_le_one_left (abs_nonneg _) (up_mem x).2.le)
  change B + |c| < up x * power γ x at hx
  change B < up x * (power γ x - c)
  rw [mul_sub]
  exact lt_sub_iff_add_lt.mpr ((add_le_add le_rfl h).trans_lt hx)

theorem weighted_power_contrast_sq_iff (hγ : 0 < γ) (c : ℝ) :
    Integrable (fun x => (up x * (power γ x - c)) ^ 2) (prior ν) ↔ γ < 1/2 := by
  have hb : MemLp (fun x => up x * c) 2 (prior ν) := by
    refine MemLp.of_bound (measurable_up.mul_const c).aestronglyMeasurable |c|
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (up_mem x).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (up_mem x).2.le
  rw [← weighted_power_sq_iff ν hγ]
  simp_rw [mul_sub]
  rw [← memLp_two_iff_integrable_sq (f := fun x : ℝ × Y => up x * power γ x - up x * c)
      ((measurable_up.mul (measurable_power γ)).sub (measurable_up.mul_const c)).aestronglyMeasurable,
    ← memLp_two_iff_integrable_sq (f := fun x : ℝ × Y => up x * power γ x)
      (measurable_up.mul (measurable_power γ)).aestronglyMeasurable]
  refine ⟨fun h => ?_,fun h => h.sub hb⟩
  simpa only [Pi.add_def,sub_add_cancel] using h.add hb

end ParticleReview.Intrinsic
