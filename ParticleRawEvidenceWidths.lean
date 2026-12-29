module

public import CompletedEvidenceComparison
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Exact widths and fractional births in the completed evidence projection

These deterministic forms of G5.53–55 take sequences of real marks.
The G5 factor acts only on the deleted marks. The width correction and
the correction for the last completed live weight together cost at most
one population mesh in `AdaptiveRule.evidence_weight_corrections`. -/

@[expose] public section
noncomputable section
open MeasureTheory Real Set NestedSampling
namespace ParticleReview

/-- Discrete summation by parts for a sequence of deletions. At the end of
a partial cell, the last term in the step integral restores the grid weight. -/
theorem exactWidth_cumulative_projection (n : ℕ) (D : ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    let P (k : ℕ) := (∑ i ∈ Finset.range k, D i) / population n
    let k := completed n t
    (widthFactor n)⁻¹ * (∑ i ∈ Finset.range k, eventWeight n (i+1) * D i) =
      r t * P k + ∫ s in 0..t, r s * P (completed n s) := by
  intro P k
  rw [(weighted_integral_completed_step n P ht).2]
  have hstep (j : ℕ) :
      (widthFactor n)⁻¹ * eventWeight n (j+1) = remainingWeight n (j+1) / population n := by
    rw [eventWeight_eq_g5 n _ (by omega), ← mul_assoc,
      inv_mul_cancel₀ (zero_lt_one.trans_le (widthFactor_relative_bounds n).1).ne', one_mul]
    rfl
  suffices h : ∀ m : ℕ,
      (widthFactor n)⁻¹ * (∑ i ∈ Finset.range m, eventWeight n (i+1) * D i) =
        remainingWeight n m * P m + ∑ i ∈ Finset.range m, eventWeight n (i+1) * P i by
    rw [h k]
    dsimp only [k]
    ring
  intro m
  induction m with
  | zero => simp [P]
  | succ m ih =>
    have hp : P (m+1) = P m + D m / population n := by
      simp only [P, Finset.sum_range_succ, add_div]
    rw [Finset.sum_range_succ, mul_add, ih, ← mul_assoc _ (eventWeight _ _) _, hstep,
      Finset.sum_range_succ, hp]
    simp only [eventWeight, Nat.add_sub_cancel]
    ring

/-- The remaining exponential mass drops by at most a fraction 1/N of
its value at the last completed event. -/
theorem remainingWeight_sub_r_le_relative (n : ℕ) (t : ℝ) :
    remainingWeight n (completed n t) - r t ≤ remainingWeight n (completed n t) / population n := by
  let a := (completed n t : ℝ) / population n
  have hN : 0 < population n := by unfold population; positivity
  have hmesh : t - a ≤ 1 / population n := by
    dsimp [a]
    rw [sub_div' hN.ne', div_le_div_iff_of_pos_right hN, completed, mul_comm t]
    exact (Nat.self_sub_floor_lt_one _).le
  have hw : remainingWeight n (completed n t) = exp (-a) := by
    simp [remainingWeight, a, population, neg_div]
  have hr : r t = exp (-a) * exp (-(t-a)) := by rw [r, ← exp_add]; ring_nf
  rw [hw, hr, ← mul_one_sub, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left
    ((sub_le_comm.mp (one_sub_le_exp_neg (t-a))).trans hmesh) (exp_pos _).le

/-- The sum of the terminal and integrated fractional birth contributions
has mass at most 1/N, even over an arbitrarily long finite interval. -/
theorem weighted_fractional_birth (n : ℕ) (B : ℕ → ℝ) (hB : ∀ j, B j ∈ Icc 0 1)
    {t : ℝ} (ht : 0 ≤ t) :
    let Δ (s : ℝ) := (population n * s - completed n s) * B (completed n s) / population n
    IntervalIntegrable (fun s => r s * Δ s) volume 0 t ∧
    r t * Δ t + (∫ s in 0..t, r s * Δ s) ∈ Icc 0 (1 / population n) := by
  intro Δ
  have hN : 0 < population n := by unfold population; positivity
  have hr : Continuous r := continuous_exp.comp continuous_neg
  have hmj : Measurable (completed n) := (measurable_const.mul measurable_id).nat_floor
  have hm : Measurable Δ :=
    (((measurable_const.mul measurable_id).sub
      ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hmj)).mul
      ((measurable_of_countable B).comp hmj)).div_const _
  have hb (s : ℝ) (hs : 0 ≤ s) : r s * Δ s ∈ Icc 0 (r s * (1 / population n)) := by
    have hθ : 0 ≤ population n * s - completed n s :=
      sub_nonneg.mpr (Nat.floor_le (mul_nonneg hN.le hs))
    refine ⟨mul_nonneg (exp_pos _).le (div_nonneg (mul_nonneg hθ (hB _).1) hN.le),
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hN.le) (exp_pos _).le⟩
    exact (mul_le_of_le_one_right hθ (hB _).2).trans (Nat.self_sub_floor_lt_one _).le
  have hi : IntervalIntegrable (fun s => r s * Δ s) volume 0 t := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
    have : IsFiniteMeasure (volume.restrict (Ioc 0 t)) := isFiniteMeasure_restrict.mpr (by simp)
    apply Integrable.of_bound (hr.measurable.mul hm).aestronglyMeasurable (1 / population n)
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc 0 t) measurableSet_Ioc] with s hs
    rw [Pi.mul_apply, Real.norm_of_nonneg (hb s hs.1.le).1]
    exact (hb s hs.1.le).2.trans (mul_le_of_le_one_left (by positivity)
      (exp_le_one_iff.mpr (neg_nonpos.mpr hs.1.le)))
  refine ⟨hi, add_nonneg (hb t ht).1
    (intervalIntegral.integral_nonneg ht fun s hs => (hb s hs.1).1), ?_⟩
  have hu := intervalIntegral.integral_mono_on ht hi
    ((hr.mul_const (1 / population n)).intervalIntegrable _ _) (fun s hs => (hb s hs.1).2)
  have hw : (∫ s in 0..t, r s) = 1 - r t := by
    simp [r, intervalIntegral.integral_comp_neg, integral_exp]
  rw [intervalIntegral.integral_mul_const, hw] at hu
  linarith only [(hb t ht).2, hu]

end ParticleReview
