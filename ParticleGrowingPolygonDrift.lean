module

public import ParticleGrowingPolygon
public import ParticleGrowingSource
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # The initial value and interpolated drift for arbitrary widths

G3.36 and G3.48. Between mesh points the slope of the drift is the
predictive drift times p/Δ. This ratio is at most one. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
open scoped NNReal ENNReal
namespace ParticleReview.Growing
variable {d n : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ}

theorem centeredRecord_increment (k : Width n) (ω : Noise M k) (j : ℕ) (f : Point d → ℝ) :
    centeredRecord S k ω (j+1) f - centeredRecord S k ω j f =
      batchInnovation S k j f ω / Real.sqrt (population n) +
        fraction k * predictiveDrift S k ω j f := by
  simp only [centeredRecord_eq_source_add_drift, sourceNumerator, batchInnovation, Finset.sum_range_succ]
  ring

def driftPath (k : Width n) (f : Point d → ℝ) (ω : Noise M k) : C(ClockInterval H, ℝ) :=
  fixedRecordPath S k f ω - fixedInnovationPath S k f ω

theorem measurable_driftPath (k : Width n) {f : Point d → ℝ} (hf : Measurable f) :
    Measurable (driftPath S k (H := H) f) :=
  (measurable_fixedRecordPath S k hf).sub (measurable_fixedInnovationPath S k hf)

theorem driftPath_eq (k : Width n) (f : Point d → ℝ) (ω : Noise M k) (t : ClockInterval H) :
    driftPath S k f ω t = centeredRecord S k ω 0 f +
      fraction k * ∑ j ∈ Finset.range (completed k H + 1),
        cellWeight k t j * predictiveDrift S k ω j f := by
  change polygon S k ω t f - _ = _
  rw [polygon_eq_sum S k ω t.2.1 (Nat.lt_succ_of_le (completed_mono k t.2.2))]
  simp only [centeredRecord_increment, mul_add, Finset.sum_add_distrib, ← mul_div_assoc,
    ← Finset.sum_div, mul_left_comm (cellWeight _ _ _) (fraction _), ← Finset.mul_sum,
    fixedInnovationPath, ContinuousMap.coe_mk]
  ring

theorem driftPath_lipschitz (k : Width n) (f : Point d → ℝ) (ω : Noise M k) {R : ℝ≥0}
    (hb : ∀ j, time k j ≤ H → |predictiveDrift S k ω j f| ≤ R) :
    LipschitzWith R (driftPath S k (H := H) f ω) := by
  have h (s t : ClockInterval H) (hst : s ≤ t) :
      dist (driftPath S k f ω t) (driftPath S k f ω s) ≤ R * dist t s := by
    rw [driftPath_eq, driftPath_eq, dist_add_left, Real.dist_eq, Subtype.dist_eq, Real.dist_eq,
      ← mul_sub, abs_mul, abs_of_pos (fraction_pos k), ← Finset.sum_sub_distrib,
      abs_of_nonneg (sub_nonneg.mpr (show (s:ℝ) ≤ t from hst))]
    let l := completed k H + 1
    let a j := cellWeight k t j - cellWeight k s j
    calc
      _ ≤ fraction k * (∑ j ∈ Finset.range l, a j * R) := by
        apply mul_le_mul_of_nonneg_left _ (fraction_pos k).le
        apply (Finset.abs_sum_le_sum_abs ..).trans
        apply Finset.sum_le_sum
        intro j hj
        have ht : time k j ≤ H :=
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
            (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) (step_pos k).le).trans
            (time_completed_le k (s.2.1.trans s.2.2))
        have ha : 0 ≤ a j := (cellWeight_sub_mem k j (show (s:ℝ) ≤ t from hst)).1
        rw [← sub_mul,abs_mul,abs_of_nonneg ha]
        exact mul_le_mul_of_nonneg_left (hb j ht) ha
      _ ≤ step k * (∑ j ∈ Finset.range l, a j * R) :=
        mul_le_mul_of_nonneg_right (fraction_le_step k) (Finset.sum_nonneg fun j _ =>
          mul_nonneg (cellWeight_sub_mem k j (show (s:ℝ) ≤ t from hst)).1 R.coe_nonneg)
      _ = _ := by
        have he : (∑ j ∈ Finset.range l, a j) = ((t:ℝ)-s) / step k :=
          sum_cellWeight_sub k s.2.1 t.2.1 (Nat.lt_succ_of_le (completed_mono k s.2.2))
            (Nat.lt_succ_of_le (completed_mono k t.2.2))
        rw [← Finset.sum_mul, he, ← mul_assoc, mul_div_cancel₀ _ (step_pos k).ne', mul_comm]
  apply LipschitzWith.of_dist_le_mul
  intro t s
  rcases le_total s t with hst | hts
  · exact h s t hst
  · rw [dist_comm,dist_comm t]
    exact h t s hts

end ParticleReview.Growing
