module

public import Challenge
public import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Uniform random-walk increments on a centred rectangular box -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace NestedSampling
variable {d : ℕ}

/-- The i-th coordinate interval is closed with half-width w i. -/
def centeredBox (w : Fin d → ℝ) : Set (Point d) :=
  WithLp.ofLp ⁻¹' Set.pi univ (fun i => Icc (-w i) (w i))

theorem mem_centeredBox {w : Fin d → ℝ} {z : Point d} :
    z ∈ centeredBox w ↔ ∀ i, |z i| ≤ w i := by
  simp only [centeredBox, mem_preimage, Set.mem_pi, mem_univ, forall_const, mem_Icc, abs_le]

theorem measurableSet_centeredBox (w : Fin d → ℝ) : MeasurableSet (centeredBox w) :=
  (MeasurableSet.univ_pi fun _ => measurableSet_Icc).preimage
    (PiLp.volume_preserving_ofLp (Fin d)).measurable

theorem volume_centeredBox {w : Fin d → ℝ} (hw : ∀ i, 0 < w i) :
    volume (centeredBox w) = ENNReal.ofReal (∏ i, 2 * w i) := by
  have hm : MeasurableSet (Set.pi univ fun i => Icc (-w i) (w i)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  rw [centeredBox, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage hm.nullMeasurableSet,
    volume_pi_pi, ENNReal.ofReal_prod_of_nonneg (fun i _ => mul_nonneg zero_le_two (hw i).le)]
  simp [Real.volume_Icc,sub_neg_eq_add,two_mul]

private theorem boxVolume_pos {w : Fin d → ℝ} (hw : ∀ i, 0 < w i) : 0 < ∏ i, 2 * w i :=
  Finset.prod_pos fun i _ => mul_pos zero_lt_two (hw i)

/-- Normalized Lebesgue measure on the box. -/
def boxIncrementLaw (w : Fin d → ℝ) : Measure (Point d) :=
  ProbabilityTheory.cond volume (centeredBox w)

theorem boxIncrementLaw_isProbabilityMeasure {w : Fin d → ℝ} (hw : ∀ i, 0 < w i) :
    IsProbabilityMeasure (boxIncrementLaw w) := by
  apply cond_isProbabilityMeasure_of_finite
  · rw [volume_centeredBox hw]
    exact (ENNReal.ofReal_pos.mpr (boxVolume_pos hw)).ne'
  · rw [volume_centeredBox hw]
    exact ENNReal.ofReal_ne_top

theorem boxIncrementLaw_measurePreserving_neg (w : Fin d → ℝ) :
    MeasurePreserving (fun z : Point d => -z) (boxIncrementLaw w) (boxIncrementLaw w) := by
  have hB := measurableSet_centeredBox w
  have he : (fun z : Point d => -z) ⁻¹' centeredBox w = centeredBox w := by
    ext z
    simp [mem_centeredBox]
  refine ⟨measurable_neg, ?_⟩
  ext s hs
  rw [Measure.map_apply measurable_neg hs,boxIncrementLaw,cond_apply hB,cond_apply hB]
  have h := (Measure.measurePreserving_neg (volume : Measure (Point d))).measure_preimage
    (hB.inter hs).nullMeasurableSet
  rw [preimage_inter,he] at h
  rw [h]

def boxIncrementDensity (w : Fin d → ℝ) : Point d → ℝ :=
  (centeredBox w).indicator (fun _ => (∏ i, 2 * w i)⁻¹)

theorem measurable_boxIncrementDensity (w : Fin d → ℝ) : Measurable (boxIncrementDensity w) :=
  measurable_const.indicator (measurableSet_centeredBox w)

theorem boxIncrementDensity_bounds {w : Fin d → ℝ} (hw : ∀ i, 0 < w i) (z : Point d) :
    boxIncrementDensity w z ∈ Icc 0 (∏ i, 2 * w i)⁻¹ := by
  have h := (inv_pos.mpr (boxVolume_pos hw)).le
  by_cases hz : z ∈ centeredBox w <;> simp [boxIncrementDensity,hz,h]

theorem boxIncrementLaw_eq_withDensity {w : Fin d → ℝ} (hw : ∀ i, 0 < w i) :
    boxIncrementLaw w = volume.withDensity (fun z => ENNReal.ofReal (boxIncrementDensity w z)) := by
  have he : (fun z => ENNReal.ofReal (boxIncrementDensity w z)) =
      (centeredBox w).indicator (fun _ => (volume (centeredBox w))⁻¹) := by
    funext z
    by_cases hz : z ∈ centeredBox w <;>
      simp [boxIncrementDensity,hz,volume_centeredBox hw,ENNReal.ofReal_inv_of_pos (boxVolume_pos hw)]
  rw [he,withDensity_indicator (measurableSet_centeredBox w),withDensity_const]
  rfl

theorem boxIncrementLaw_absolutelyContinuous {w : Fin d → ℝ} (hw : ∀ i, 0 < w i) :
    boxIncrementLaw w ≪ volume := by
  rw [boxIncrementLaw_eq_withDensity hw]
  exact withDensity_absolutelyContinuous _ _

end NestedSampling
