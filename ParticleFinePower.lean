module

public import ParticleFineExponential

/-! # Positive powers of the exponential law

Map a rate-c exponential variable z to C z^p. The law is defined for
real parameters, and its open lower tails are evaluated for positive C
and p. All comparisons of powers take place on the positive half line,
which has full probability under the original exponential measure. -/

@[expose] public section
noncomputable section
open MeasureTheory Real Set
namespace ParticleReview.Shrinking
variable {c C p : ℝ}

/-- Law of C times the p-th power of an exponential variable of rate c. -/
def finePowerLaw (hc : 0 < c) (C p : ℝ) : Measure ℝ :=
  (fineExponential hc : Measure ℝ).map (fun z : ℝ => C * z ^ p)

private theorem measurable_power_map (C p : ℝ) : Measurable (fun z : ℝ => C * z ^ p) := by
  fun_prop

instance finePowerLaw_isProbabilityMeasure (hc : 0 < c) (C p : ℝ) :
    IsProbabilityMeasure (finePowerLaw hc C p) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_power_map C p).aemeasurable).mpr inferInstance

/-- A strict level transformed by the same power has the original
exponential lower-tail probability. -/
theorem finePowerLaw_at (hc : 0 < c) (hC : 0 < C) (hp : 0 < p) {a : ℝ} (ha : 0 < a) :
    (finePowerLaw hc C p).real (Iio (C * a^p)) = 1 - exp (-(c*a)) := by
  rw [← fineExponential_Iio_of_nonneg hc ha.le,finePowerLaw,measureReal_def,
    Measure.map_apply (measurable_power_map C p) measurableSet_Iio]
  apply measureReal_congr
  have hz : ∀ᵐ z ∂(fineExponential hc : Measure ℝ), 0 < z := by
    rw [ae_iff]
    simp only [not_lt]
    exact fineExponential_Iic_zero hc
  filter_upwards [hz] with z hz
  exact propext ((mul_lt_mul_iff_right₀ hC).trans (rpow_lt_rpow_iff hz.le ha.le hp))

/-- Distribution on every strict lower half line, including at zero. -/
theorem finePowerLaw_Iio (hc : 0 < c) (hC : 0 < C) (hp : 0 < p) (a : ℝ) :
    (finePowerLaw hc C p).real (Iio a) =
      if 0 < a then 1 - exp (-(c * ((a/C)^(1/p)))) else 0 := by
  split
  · rename_i ha
    have hx : 0 < a/C := div_pos ha hC
    have ht := finePowerLaw_at hc hC hp (rpow_pos_of_pos hx (1/p))
    rw [one_div] at ht ⊢
    rwa [rpow_inv_rpow hx.le hp.ne',mul_div_cancel₀ _ hC.ne'] at ht
  rename_i ha
  rw [finePowerLaw,measureReal_def,Measure.map_apply (measurable_power_map C p) measurableSet_Iio]
  suffices (fineExponential hc : Measure ℝ) ((fun z : ℝ => C * z ^ p) ⁻¹' Iio a) = 0 by
    rw [this,ENNReal.toReal_zero]
  refine measure_mono_null ?_ (fineExponential_Iic_zero hc)
  intro z hz
  exact le_of_not_gt fun h => ha ((mul_pos hC (rpow_pos_of_pos h p)).trans hz)

end ParticleReview.Shrinking
