module

public import BirthNoiseLimit
import Mathlib.MeasureTheory.Function.Floor

/-! # Completing the last cell of a deterministic sum

The last possibly partial cell has the index after all completed
replacements. Its length is less than a population reciprocal. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Set
namespace ParticleReview.Growing

theorem section_cell_integrable (n : ℕ) (H : ℝ) (u : ℕ → ℝ) :
    IntegrableOn (fun s => u (NestedSampling.completed n s)) (Ioc 0 H) := by
  let k := NestedSampling.completed n H
  have hn : 0 < population n := by unfold population; positivity
  have hm : Measurable (NestedSampling.completed n) :=
    (measurable_id.const_mul (population n)).nat_floor
  refine Integrable.of_bound ((measurable_of_countable u).comp hm).aestronglyMeasurable
    (∑ j ∈ Finset.range (k+1), |u j|) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have he : NestedSampling.completed n s ≤ k :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left hs.2 hn.le)
  exact Finset.single_le_sum (f := fun j => |u j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le he))

/-- Compare an integral against a sum over full cells. The discrepancy
integral includes all cells and needs no separate indicator at the end. -/
theorem section_cell_sum {H : ℝ} {R : ℝ → ℝ} (n : ℕ) (hH : 0 ≤ H)
    (hR : IntegrableOn R (Ioc 0 H)) (u : ℕ → ℝ) :
    |(∫ s in Ioc 0 H, R s) -
        (∑ i ∈ Finset.range (NestedSampling.completed n H), u i) / population n| ≤
      (∫ s in Ioc 0 H, |R s - u (NestedSampling.completed n s)|) +
        |u (NestedSampling.completed n H)| / population n := by
  have hn : 0 < population n := by unfold population; positivity
  refine (abs_sub_le _ (∫ s in Ioc 0 H, u (NestedSampling.completed n s)) _).trans
    (add_le_add ?_ ?_)
  · rw [← integral_sub hR (section_cell_integrable n H u)]
    exact abs_integral_le_integral_abs
  · rw [← intervalIntegral.integral_of_le hH, NestedSampling.integral_completed_step n u hH,
      ← sub_div, add_sub_cancel_left, abs_div, abs_of_pos hn, abs_mul,
      abs_of_nonneg (show 0 ≤ population n * H - NestedSampling.completed n H from
        sub_nonneg.mpr (Nat.floor_le (mul_nonneg hn.le hH)))]
    apply div_le_div_of_nonneg_right _ hn.le
    apply mul_le_of_le_one_left (abs_nonneg _)
    rw [sub_le_iff_le_add']
    exact (Nat.lt_floor_add_one _).le

end ParticleReview.Growing
