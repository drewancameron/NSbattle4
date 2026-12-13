module

public import EvidenceRecordedCalibration
public import CutoffTimeStrip
public import BirthNoiseLimit

/-! # The time spent between the fitted cell cut and the physical cut -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Topology Classical
namespace NestedSampling
variable {d : ℕ}

/-- On every cell the discrepancy between the mesh time and physical time
is at most one step. -/
theorem evidence_grid_time_bounds (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (completed n s : ℝ)/population n ≤ s ∧
    s ≤ ((completed n s : ℝ)+1)/population n := by
  have hN : 0 < population n := by unfold population; positivity
  exact ⟨(div_le_iff₀ hN).mpr (by simpa [completed, mul_comm] using Nat.floor_le (mul_nonneg hN.le hs)),
    (le_div_iff₀ hN).mpr (by simpa [completed, mul_comm] using (Nat.lt_floor_add_one (population n*s)).le)⟩

theorem evidence_grid_mass_bounds (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    |r ((completed n s : ℝ)/population n) - r s| ≤ 1/population n := by
  have h := remainingWeight_sub_r_bounds n hs
  simpa only [abs_of_nonneg h.1, remainingWeight, r, population, neg_div] using
    (show |remainingWeight n (completed n s) - r s| ≤ 1/population n by rw [abs_of_nonneg h.1]; exact h.2)

/-- If the two seed cuts disagree, the physical mass is close to the
exponential clock. One calibration event suffices for every cell and seed. -/
theorem recordedGridCut_disagreement (M : Model d) (n : ℕ) (X : Label n → Point d)
    {η : ℝ} (hfit : ∀ a ∈ Icc (0:ℝ) 1, |fittedMass M X a-a| ≤ η)
    {s : ℝ} (hs : 0 ≤ s) (x : Point d)
    (hd : ¬ (recordedPotentialCut (M.V ∘ X) (r ((completed n s:ℝ)/population n)) (M.V x) ↔
      M.mass x < r s)) :
    |r s - M.mass x| ≤ η + 1/population n := by
  let a := r ((completed n s : ℝ)/population n)
  have hN : 0 < population n := by unfold population; positivity
  have ha : a ∈ Icc (0:ℝ) 1 := ⟨(Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (Nat.cast_nonneg _) hN.le))⟩
  change ¬ (recordedPotentialCut (M.V ∘ X) a (M.V x) ↔ _) at hd
  rw [recordedPotentialCut_iff M X ha, fittedCut_iff] at hd
  have he := abs_le.mp (hfit a ha)
  have hw : |a-r s| ≤ 1/population n := evidence_grid_mass_bounds n hs
  have hw' := abs_le.mp hw
  by_cases h : M.mass x < fittedMass M X a
  · have h' : ¬ M.mass x < r s := fun h' => hd (iff_of_true h h')
    exact abs_le.mpr ⟨by linarith, by linarith [abs_nonneg (fittedMass M X a - a), hfit a ha, one_div_pos.mpr hN]⟩
  · have h' : M.mass x < r s := by_contra fun h' => hd (iff_of_false h h')
    exact abs_le.mpr ⟨by linarith [abs_nonneg (fittedMass M X a - a), hfit a ha, one_div_pos.mpr hN],
      by linarith⟩

/-- Uniform in every seed, the accumulated cut discrepancy is controlled by
the width of its time strip, including the grid rounding allowance. -/
theorem recordedGridCut_strip_integral_le (H m : ℝ) {w c a b : ℝ}
    (hw : 0 ≤ w) (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : b ≤ H) :
    (∫ s in Ioo a b, if |r s-m| ≤ w then c else 0) ≤ c*(2*Real.exp H*w) := by
  let S := {s | |r s-m| ≤ w}
  have hm : MeasurableSet S := by unfold S r; exact measurableSet_le (by fun_prop) measurable_const
  have hsub : S ∩ Ioo a b ⊆ {s | |r s-m| ≤ w} ∩ Icc 0 H := fun _ hx =>
    ⟨hx.1,ha.trans hx.2.1.le,hx.2.2.le.trans hb⟩
  have hv := (measureReal_mono hsub (measure_ne_top_of_subset inter_subset_right
    (measure_Icc_lt_top (μ := volume) (a := 0) (b := H)).ne)).trans (volumeReal_cutoffTimeStrip_le H m hw)
  change (∫ s in Ioo a b, S.indicator (fun _ => c) s) ≤ _
  rw [setIntegral_indicator hm, setIntegral_const, smul_eq_mul, inter_comm, mul_comm _ c]
  exact mul_le_mul_of_nonneg_left hv hc

theorem integrableOn_evidence_grid_steps (n i : ℕ) (f : ℕ → ℝ) :
    IntegrableOn (fun s => f (completed n s)) (Ioo 0 ((i:ℝ)/population n)) := by
  have hN : 0 < population n := by unfold population; positivity
  have hm : Measurable (fun s => f (completed n s)) :=
    (measurable_of_countable f).comp ((measurable_const.mul measurable_id).nat_floor)
  refine IntegrableOn.of_bound (by simp [Real.volume_Ioo]) hm.aestronglyMeasurable
    (∑ l ∈ Finset.range (i+1), |f l|) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hx : completed n s ≤ i := by
    rw [← completed_grid n i]
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left hs.2.le hN.le)
  exact Finset.single_le_sum (fun l _ => abs_nonneg (f l)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hx))

/-- A completed step function integrates exactly on any pair of mesh endpoints. -/
theorem evidence_setIntegral_grid_steps (n j k : ℕ) (hjk : j ≤ k) (f : ℕ → ℝ) :
    (∫ s in Ioo ((j:ℝ)/population n) ((k:ℝ)/population n), f (completed n s)) =
      (1/population n) * ∑ l ∈ Finset.Ico j k, f l := by
  have hN : 0 < population n := by unfold population; positivity
  have hend (i : ℕ) :
      (∫ s in (0:ℝ)..((i:ℝ)/population n), f (completed n s)) = (∑ l ∈ Finset.range i, f l)/population n := by
    rw [integral_completed_step n f (div_nonneg (Nat.cast_nonneg _) hN.le), completed_grid,
      mul_div_cancel₀ _ hN.ne', sub_self, zero_mul, add_zero]
  have hI (i : ℕ) : IntervalIntegrable (fun s => f (completed n s)) volume 0 ((i:ℝ)/population n) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (div_nonneg (Nat.cast_nonneg _) hN.le)).mpr
      (integrableOn_evidence_grid_steps n i f)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr hjk) hN.le), ← intervalIntegral.integral_interval_sub_left (hI k) (hI j),
    hend, hend, ← sub_div, ← Finset.sum_range_add_sum_Ico f hjk]
  ring

end NestedSampling
