module

public import EvidenceCalibrationTarget
import Mathlib.Data.Fin.Tuple.Sort

/-! # Calibration using only the initial live cloud

The strict cut is a finite count of recorded potentials. This module proves
convergence of its prior mass and of the population variance at the fitted
cut. `EvidenceCompactQuadrature` proves the quadrature limit when the same
initial particles supply the fit and the transition weights.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace NestedSampling
open EvidenceCalibration
variable {d n k l : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Query a potential v using the N recorded initial potentials z. At an
interior mass a, the number of entries ≤ v must be strictly below N a.
Mass one keeps every point. -/
def recordedPotentialCut (z : Label n → ℝ) (a v : ℝ) : Prop :=
  1 ≤ a ∨ cdf z v < a

theorem measurableSet_recordedPotentialCut {z : Ω → Label n → ℝ} {a v : Ω → ℝ}
    (hz : Measurable z) (ha : Measurable a) (hv : Measurable v) :
    MeasurableSet {y | recordedPotentialCut (z y) (a y) (v y)} :=
  (measurableSet_le measurable_const ha).union (measurableSet_lt (measurable_cdf hz hv) ha)

/-- The count implements the strict empirical order-statistic cut even on ties. -/
theorem recordedPotentialCut_iff (M : Model d) (X : Label n → Point d) {a : ℝ}
    (ha : a ∈ Icc 0 1) (x : Point d) :
    recordedPotentialCut (M.V ∘ X) a (M.V x) ↔ fittedCut M X a x := by
  rcases ha.1.eq_or_lt with hz | hp
  · subst a
    have hn : 0 ≤ cdf (M.V ∘ X) (M.V x) := by unfold cdf; positivity
    simp [recordedPotentialCut, hn.not_gt]
  rcases ha.2.eq_or_lt with ho | hu
  · subst a
    simp [recordedPotentialCut]
  have h : a ∈ Ioo 0 1 ∧ 0 < n+2 := ⟨⟨hp,hu⟩, by omega⟩
  rw [recordedPotentialCut, fittedCut, quantile, dite_eq_left h,
    cdf_lt_iff _ _ (Tuple.monotone_sort _) h]

theorem prior_recordedPotentialCut (M : Model d) (X : Label n → Point d) {a : ℝ}
    (ha : a ∈ Icc 0 1) :
    M.prior.real {x | recordedPotentialCut (M.V ∘ X) a (M.V x)} = fittedMass M X a := by
  simp only [recordedPotentialCut_iff M X ha, prior_fittedCut]

/-- Outer probability of an initial-cloud event under the physical sampler. -/
theorem recordedInitial_outer_le (M : Model d) (n : ℕ) (E : Set (Label n → Point d)) :
    runLaw M.toSamplerData n (Prod.fst ⁻¹' E) ≤ (Measure.pi fun _ : Label n => M.prior) E := by
  have h : MeasurePreserving Prod.fst (runLaw M.toSamplerData n)
      (Measure.pi fun _ : Label n => M.prior) := measurePreserving_fst
  exact (Measure.le_map_apply h.measurable.aemeasurable E).trans_eq (congrArg (· E) h.map_eq)

/-- A within-run variant of C1 (34) with m = N. The original iid cloud
supplies all calibration points. -/
theorem recordedFittedMass_rate (M : Model d) (n : ℕ) :
    (runLaw M.toSamplerData n).real
      {ω | ∃ a ∈ Icc (0 : ℝ) 1, 2 / Real.sqrt (Real.sqrt (population n)) <
        |fittedMass M ω.1 a - a|} ≤ 1 / Real.sqrt (Real.sqrt (population n)) := by
  simpa only [population, Nat.cast_add, Nat.cast_ofNat, measureReal_def, preimage_ofPred_eq] using
    (ENNReal.toReal_mono (measure_ne_top _ _) (recordedInitial_outer_le M n _)).trans
      (fittedMass_rate M (m := n+2) (by omega))

theorem recordedFittedMass_consistent (M : Model d) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ∃ a ∈ Icc (0 : ℝ) 1, ε ≤ |fittedMass M ω.1 a - a|}) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((fittedMass_consistent M hε).comp (tendsto_add_atTop_nat 2)) (fun _ => bot_le) (fun n =>
      recordedInitial_outer_le M n {X | ∃ a ∈ Icc (0 : ℝ) 1, ε ≤ |fittedMass M X a - a|})

/-- Uniform consistency of the prior masses of the recorded strict cuts. -/
theorem recordedPotentialCut_consistent (M : Model d) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ∃ a ∈ Icc (0 : ℝ) 1, ε ≤ |M.prior.real
        {x | recordedPotentialCut (M.V ∘ ω.1) a (M.V x)} - a|}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (recordedFittedMass_consistent M hε) (fun _ => bot_le) (fun n => measure_mono ?_)
  rintro ω ⟨a,ha,h⟩
  rw [prior_recordedPotentialCut M ω.1 ha] at h
  exact ⟨a,ha,h⟩

/-- The C1 (56) target fitted to the original initialization converges on
the run law. This target retains the exact prior and birth-time integrals. -/
theorem recordedCalibrationTarget_consistent (M : Model d) (tests : Tests M k l)
    {H ε : ℝ} (hH : 0 ≤ H) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |calibratedEvidenceVariance M H ω.1 - limitCov M tests H .evidence H .evidence|})
      atTop (𝓝 0) :=
  calibratedEvidenceVariance_consistent_rows M tests hH (tendsto_add_atTop_nat 2) (fun _ => Prod.fst)
    (fun _ => measurePreserving_fst) ε hε

end NestedSampling
