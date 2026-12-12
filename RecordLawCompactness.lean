module

public import RecordLimit
public import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Compactness and identification of the physical record laws -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric TopologicalSpace
open scoped Topology ENNReal NNReal BoundedContinuousFunction

namespace NestedSampling
variable {d : ℕ}

/-- Finite physical measures with the weak topology form a separable space. -/
theorem separableSpace_finite_physical_measures :
    SeparableSpace (FiniteMeasure (Point d)) := by
  let : TopologicalSpace.PseudoMetrizableSpace (FiniteMeasure (Point d)) :=
    pseudoMetrizable_finite_physical_measures
  let K (n : ℕ) := closedBall (0 : Point d) (n : ℝ)
  let S (i : ℕ × ℕ) := {μ : FiniteMeasure (Point d) | μ.mass ≤ (i.1 : ℝ≥0) ∧ μ (K i.2)ᶜ = 0}
  have hs : IsSeparable (⋃ i, S i) := isSeparable_iUnion.mpr
    (fun i => (isCompact_setOfPred_finiteMeasure_le_of_isCompact (i.1 : ℝ≥0)
      (isCompact_closedBall (0 : Point d) (i.2 : ℝ))).isSeparable)
  apply Dense.isSeparable_iff _ |>.mp hs
  intro μ
  obtain ⟨m, hm⟩ := exists_nat_ge μ.mass
  apply mem_closure_of_tendsto (f := fun n : ℕ => μ.restrict (K n)) (b := atTop)
  · apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    have h := tendsto_setIntegral_of_monotone (μ := (μ : Measure (Point d)))
      (fun n : ℕ => (isClosed_closedBall (x := (0 : Point d)) (ε := (n : ℝ))).measurableSet)
      (fun i j hij => closedBall_subset_closedBall (Nat.cast_le.mpr hij))
      (f.integrable _).integrableOn
    simpa only [K, FiniteMeasure.restrict_measure_eq, iUnion_closedBall_nat, Measure.restrict_univ]
      using h
  · apply Eventually.of_forall
    intro n
    apply mem_iUnion.mpr
    refine ⟨(m, n), ?_⟩
    constructor
    · exact (FiniteMeasure.restrict_mass ..).le.trans ((μ.apply_le_mass _).trans hm)
    · change (μ.restrict (K n)) (K n)ᶜ = 0
      rw [FiniteMeasure.restrict_apply μ (K n) isClosed_closedBall.measurableSet.compl,
        compl_inter_self]
      change ((μ : Measure (Point d)) ∅).toNNReal = 0
      simp

/-- Prokhorov compactness of the whole family of row laws on a fixed horizon. -/
theorem isCompact_closure_recordPathLaw (M : Model d) {H : ℝ} (hH : 0 ≤ H) :
    IsCompact (closure (range (fun n => recordPathLaw M n H))) := by
  apply isCompact_closure_of_isTightMeasureSet
  convert isTightMeasureSet_recordMeasurePath M hH using 1
  ext μ
  constructor
  · rintro ⟨ν, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    exact ⟨recordPathLaw M n H, ⟨n, rfl⟩, rfl⟩

/-- A common weak subsequential limit determines the full sequence of row laws. -/
theorem tendsto_recordPathLaw_of_identification (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    (P : ProbabilityMeasure C(Icc 0 H, FiniteMeasure (Point d)))
    (hID : ∀ (row : ℕ → ℕ), Tendsto row atTop atTop → ∀ Q,
      Tendsto (fun j => recordPathLaw M (row j) H) atTop (𝓝 Q) → Q = P) :
    Tendsto (fun n => recordPathLaw M n H) atTop (𝓝 P) := by
  let : TopologicalSpace.PseudoMetrizableSpace (FiniteMeasure (Point d)) :=
    pseudoMetrizable_finite_physical_measures
  let : SeparableSpace (FiniteMeasure (Point d)) := separableSpace_finite_physical_measures
  let : SecondCountableTopology (FiniteMeasure (Point d)) := by
    let := pseudoMetrizableSpaceUniformity (FiniteMeasure (Point d))
    have := pseudoMetrizableSpaceUniformity_countably_generated (FiniteMeasure (Point d))
    exact UniformSpace.secondCountable_of_separable _
  apply Filter.tendsto_of_subseq_tendsto
  intro row hr
  obtain ⟨Q, -, sub, hsub, hlim⟩ := (isCompact_closure_recordPathLaw M hH).tendsto_subseq
    (x := fun j => recordPathLaw M (row j) H) (fun j => subset_closure (mem_range_self _))
  exact ⟨sub, (hID (row ∘ sub) (hr.comp hsub.tendsto_atTop) Q hlim) ▸ hlim⟩

/-- Weak convergence to a deterministic path gives vanishing row probability outside
every open neighborhood of that path. -/
theorem tendsto_runLaw_recordMeasurePath_compl (M : Model d) {H : ℝ}
    (p : C(Icc 0 H, FiniteMeasure (Point d)))
    (hl : Tendsto (fun n => recordPathLaw M n H) atTop (𝓝 (diracProba p)))
    {U : Set C(Icc 0 H, FiniteMeasure (Point d))} (hU : IsOpen U) (hp : p ∈ U) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | recordMeasurePath M n ω H ∉ U})
      atTop (𝓝 0) := by
  let : TopologicalSpace.PseudoMetrizableSpace (FiniteMeasure (Point d)) :=
    pseudoMetrizable_finite_physical_measures
  have h := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hl hU.isClosed_compl
  change _ ≤ Measure.dirac p Uᶜ at h
  rw [Measure.dirac_apply' _ hU.measurableSet.compl, indicator_of_notMem (notMem_compl_iff.mpr hp)] at h
  apply tendsto_of_le_liminf_of_limsup_le bot_le
  change (atTop.limsup fun n => runLaw M.toSamplerData n ((fun ω => recordMeasurePath M n ω H) ⁻¹' Uᶜ)) ≤ 0
  simpa only [recordPathLaw, ProbabilityMeasure.coe_mk,
    Measure.map_apply (measurable_recordMeasurePath M _ _) hU.measurableSet.compl] using h

end NestedSampling
