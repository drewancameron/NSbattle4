module

public import ParticleHardVariation
public import Mathlib.Probability.ConditionalProbability

/-! # Hard ellipsoid redraws under a truncated square prior

Conditioning the uniform prior on any positive-mass measurable region
increases the averaged variation bound by at most the reciprocal of its
mass. No regularity of the truncation boundary is needed. The two
coordinates retain their second moments and the score law has no atoms. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
namespace ParticleReview.Hard
open CurvedRidge

variable {A : Set (ℝ × ℝ)}

theorem truncated_probability (ha : 0 < prior.real A) : IsProbabilityMeasure prior[|A] :=
  cond_isProbabilityMeasure (ENNReal.toReal_pos_iff.mp ha).1.ne'

theorem truncated_domination (hA : MeasurableSet A) (V : Set (ℝ × ℝ)) :
    (prior[|A]).real V ≤ (prior.real A)⁻¹ * prior.real V := by
  rw [measureReal_def,cond_apply hA,ENNReal.toReal_mul,ENNReal.toReal_inv]
  exact mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_right)
    (inv_nonneg.mpr ENNReal.toReal_nonneg)

/-- The density bound and hence the operator estimate are uniform over
every current point, including points outside the truncation region. -/
theorem truncated_averaged (hA : MeasurableSet A) (ha : 0 < prior.real A) :
    Averaged ellipsoid (fun _ => prior[|A]) ((prior.real A)⁻¹ * 64) := by
  apply averaged_of_density (inv_nonneg.mpr ha.le)
  exact fun _ V _ _ => truncated_domination hA V

theorem truncated_ac (hA : MeasurableSet A) : prior[|A] ≪ prior := by
  intro V hv
  rw [cond_apply hA,measure_mono_null inter_subset_right hv,mul_zero]

theorem truncated_coordinates (hA : MeasurableSet A) (ha : 0 < prior.real A) :
    MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 prior[|A] ∧
    MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 prior[|A] := by
  let := truncated_probability ha
  have hu : ∀ᵐ x ∂unitDraw, ‖x‖ ≤ 1 := by
    filter_upwards [show ∀ᵐ x ∂unitDraw, x ∈ Ioo (0:ℝ) 1 from
      ae_restrict_mem measurableSet_Ioo] with x hx
    exact (abs_of_pos hx.1).trans_le hx.2.le
  have hf : MeasurePreserving Prod.fst prior unitDraw := measurePreserving_fst
  have hs : MeasurePreserving Prod.snd prior unitDraw := measurePreserving_snd
  exact ⟨.of_bound measurable_fst.aestronglyMeasurable 1
    ((truncated_ac hA).ae_le (hf.quasiMeasurePreserving.ae hu)),
    .of_bound measurable_snd.aestronglyMeasurable 1
      ((truncated_ac hA).ae_le (hs.quasiMeasurePreserving.ae hu))⟩

theorem truncated_atomless (hA : MeasurableSet A) (ha : 0 < prior.real A) :
    NullSingletonClass ((prior[|A]).map score) := by
  let := truncated_probability ha
  constructor
  intro c
  rw [Measure.map_apply measurable_score (measurableSet_singleton c)]
  apply truncated_ac hA
  rw [← Measure.map_apply measurable_score (measurableSet_singleton c)]
  exact measure_singleton _

end ParticleReview.Hard
