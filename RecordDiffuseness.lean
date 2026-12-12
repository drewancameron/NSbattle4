module

public import RecordLimit
public import PriorMass
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Integral.Regular
public import Mathlib.Topology.ContinuousMap.CompactlySupported

/-! # Domination and simultaneous mass-level diffuseness of historical record limits -/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Topology BoundedContinuousFunction
open scoped Topology ENNReal NNReal

namespace NestedSampling
variable {d : ℕ}

/-- Upper-tail interface on the actual row laws, with the record interpolated at H. -/
def RecordEndpointTail (M : Model d) (H : ℝ) (A B : ℝ≥0) : Prop :=
  ∀ (f : Point d →ᵇ ℝ), 0 ≤ f → HasCompactSupport (f : Point d → ℝ) →
    ∀ η : ℝ, 0 < η → Tendsto (fun n => runLaw M.toSamplerData n
      {ω | (A : ℝ) * (∫ x, f x ∂M.prior) + (B : ℝ) * (∫ x, f x ∂volume) + η <
        recordAt M n ω H f}) atTop (𝓝 0)

/-- Tightness of the row laws implies that every weak path-law limit gives full mass
to its topological support. This permits simultaneous use of any family of closed
almost-sure test inequalities. -/
theorem ae_mem_recordPathLimit_support (M : Model d) {H : ℝ} (hH : 0 ≤ H) (row : ℕ → ℕ)
    {Q : ProbabilityMeasure C(Icc 0 H, FiniteMeasure (Point d))}
    (hlim : Tendsto (fun j => recordPathLaw M (row j) H) atTop (𝓝 Q)) :
    (Q : Measure C(Icc 0 H, FiniteMeasure (Point d))).support ∈ ae (Q : Measure _) := by
  have : TopologicalSpace.PseudoMetrizableSpace (FiniteMeasure (Point d)) :=
    pseudoMetrizable_finite_physical_measures
  let μ := (Q : Measure C(Icc 0 H, FiniteMeasure (Point d)))
  change μ μ.supportᶜ = 0
  rw [μ.isOpen_compl_support.measurableSet.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top μ _)]
  apply le_antisymm _ bot_le
  refine iSup_le fun F => iSup_le fun hFs => iSup_le fun hF => le_of_forall_gt fun ε hε => ?_
  obtain ⟨δ, hδ, hδε⟩ := exists_between hε
  obtain ⟨P, hP, htail⟩ := recordMeasurePath_compact_containment M hH hδ
  have hrow (j : ℕ) : (recordPathLaw M (row j) H : Measure _) Pᶜ ≤ δ := by
    change (runLaw M.toSamplerData (row j)).map _ Pᶜ ≤ δ
    rw [Measure.map_apply (measurable_recordMeasurePath M _ H) hP.measurableSet.compl]
    exact (htail _).le
  have hcompl : μ Pᶜ ≤ δ := (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim
    hP.isClosed.isOpen_compl).trans (liminf_le_of_frequently_le' (Eventually.of_forall hrow).frequently)
  have hzero : μ (F ∩ P) = 0 := μ.measure_eq_zero_of_isCompact_subset_compl_support
    (hP.inter_left hF) (inter_subset_left.trans hFs)
  rw [← measure_inter_add_sdiff F hP.measurableSet, hzero, zero_add]
  exact ((μ.mono (sdiff_subset_compl F P)).trans hcompl).trans_lt hδε

/-- A fixed endpoint tail bound holds at every path in the support of the limit law.
The support is independent of the test. -/
theorem recordTest_le_on_support_of_tail (M : Model d) {H : ℝ} (t : Icc 0 H)
    {A B : ℝ≥0} (htail : RecordEndpointTail M t A B) (row : ℕ → ℕ)
    (hr : Tendsto row atTop atTop) {Q : ProbabilityMeasure C(Icc 0 H, FiniteMeasure (Point d))}
    (hlim : Tendsto (fun j => recordPathLaw M (row j) H) atTop (𝓝 Q))
    {p : C(Icc 0 H, FiniteMeasure (Point d))} (hp : p ∈ (Q : Measure _).support)
    (f : Point d →ᵇ ℝ) (hf : 0 ≤ f) (hfc : HasCompactSupport (f : Point d → ℝ)) :
    (∫ x, f x ∂(p t : Measure (Point d))) ≤
      (A : ℝ) * (∫ x, f x ∂M.prior) + (B : ℝ) * ∫ x, f x ∂volume := by
  have : TopologicalSpace.PseudoMetrizableSpace (FiniteMeasure (Point d)) :=
    pseudoMetrizable_finite_physical_measures
  let v := (A : ℝ) * (∫ x, f x ∂M.prior) + (B : ℝ) * ∫ x, f x ∂volume
  let V (q : C(Icc 0 H, FiniteMeasure (Point d))) := ∫ x, f x ∂(q t : Measure (Point d))
  have hc : Continuous V := (FiniteMeasure.continuous_integral_boundedContinuousFunction f).comp
    (continuous_eval_const t)
  change V p ≤ v
  by_contra! h
  obtain ⟨z, hz₁, hz₂⟩ := exists_between h
  let G := {q | z < V q}
  have hG : IsOpen G := isOpen_lt continuous_const hc
  have hrow (n : ℕ) : (recordPathLaw M n H : Measure _) G =
      runLaw M.toSamplerData n {ω | v + (z-v) < recordAt M n ω t f} := by
    change (runLaw M.toSamplerData n).map _ G = _
    rw [Measure.map_apply (measurable_recordMeasurePath M _ H) hG.measurableSet]
    congr 1
    ext ω
    change z < (∫ x, f x ∂(recordMeasureAt M n ω t : Measure (Point d))) ↔ _
    simp [integral_recordMeasureAt M n ω t.2.1]
  have hzero : (Q : Measure _) G = 0 := by
    apply le_antisymm _ bot_le
    apply (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hG).trans
    simp only [hrow]
    exact ((htail f hf hfc _ (sub_pos.mpr hz₁)).comp hr).liminf_eq.le
  exact (Measure.subset_compl_support_of_isOpen hG hzero hz₂) hp

/-- Compactly supported tests determine order against a locally finite upper
measure, even if that measure has infinite total mass. -/
private theorem measure_le_of_nonneg_compact_tests (μ : FiniteMeasure (Point d))
    (ν : Measure (Point d)) [IsFiniteMeasureOnCompacts ν] [Measure.InnerRegularCompactLTTop ν]
    (h : ∀ f : Point d →ᵇ ℝ, 0 ≤ f → HasCompactSupport (f : Point d → ℝ) →
      (∫ x, f x ∂(μ : Measure _)) ≤ ∫ x, f x ∂ν) : (μ : Measure _) ≤ ν := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [hs.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top (μ : Measure _) s)]
  refine iSup_le fun K => iSup_le fun hKs => iSup_le fun hK => ?_
  apply le_trans _ (ν.mono hKs)
  change (μ : Measure (Point d)) K ≤ ν K
  rw [hK.measure_eq_biInf_integral_hasCompactSupport ν]
  refine le_iInf fun f => le_iInf fun hf => le_iInf fun hfc => le_iInf fun hfK => le_iInf fun hp => ?_
  let g : CompactlySupportedContinuousMap (Point d) ℝ := ⟨⟨f, hf⟩, hfc⟩
  apply le_trans _ (ENNReal.ofReal_le_ofReal (h g.toBoundedContinuousFunction hp hfc))
  apply (hf.integrable_of_hasCompactSupport (μ := (μ : Measure _)) hfc).measure_le_integral
  · exact ae_of_all _ hp
  · exact fun x hx => (hfK hx).ge

/-- At any support path, order holds as an inequality of physical measures for
every time at which the finite-row tail estimate is available. -/
theorem recordMeasure_le_on_support_of_tail (M : Model d) {H : ℝ} (t : Icc 0 H)
    {A B : ℝ≥0} (htail : RecordEndpointTail M t A B) (row : ℕ → ℕ)
    (hr : Tendsto row atTop atTop) {Q : ProbabilityMeasure C(Icc 0 H, FiniteMeasure (Point d))}
    (hlim : Tendsto (fun j => recordPathLaw M (row j) H) atTop (𝓝 Q))
    {p : C(Icc 0 H, FiniteMeasure (Point d))} (hp : p ∈ (Q : Measure _).support) :
    (p t : Measure (Point d)) ≤ A • M.prior + B • volume := by
  have : IsFiniteMeasureOnCompacts (A • M.prior + B • (volume : Measure (Point d))) :=
    ⟨fun K hK => by
      rw [Measure.add_apply]
      exact ENNReal.add_lt_top.mpr ⟨hK.measure_lt_top, hK.measure_lt_top⟩⟩
  apply measure_le_of_nonneg_compact_tests
  intro f hf hfc
  rw [integral_add_measure (f.integrable (A • M.prior)) (f.continuous.integrable_of_hasCompactSupport hfc),
    integral_smul_nnreal_measure, integral_smul_nnreal_measure]
  exact recordTest_le_on_support_of_tail M t htail row hr hlim hp f hf hfc

/-- Time-specific deterministic tail bounds yield simultaneous physical measure
domination at every time, with the original time-specific constants. -/
theorem ae_recordPathLimit_le_time_bounds (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    (A B : Icc 0 H → ℝ≥0) (htail : ∀ t : Icc 0 H, RecordEndpointTail M t (A t) (B t)) (row : ℕ → ℕ)
    (hr : Tendsto row atTop atTop) {Q : ProbabilityMeasure C(Icc 0 H, FiniteMeasure (Point d))}
    (hlim : Tendsto (fun j => recordPathLaw M (row j) H) atTop (𝓝 Q)) :
    ∀ᵐ p : C(Icc 0 H, FiniteMeasure (Point d)) ∂(Q : Measure _),
      ∀ t, (p t : Measure (Point d)) ≤ A t • M.prior + B t • volume := by
  filter_upwards [ae_mem_recordPathLimit_support M hH row hlim] with p hp
  exact fun t => recordMeasure_le_on_support_of_tail M t (htail t) row hr hlim hp

/-- On one full-probability event all historical measures are bounded by Aπ+B dx.
Here A and B are the constants of the endpoint tail estimate at H. -/
theorem ae_recordPathLimit_le_prior_add_volume (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    {A B : ℝ≥0} (htail : RecordEndpointTail M H A B) (row : ℕ → ℕ)
    (hr : Tendsto row atTop atTop) {Q : ProbabilityMeasure C(Icc 0 H, FiniteMeasure (Point d))}
    (hlim : Tendsto (fun j => recordPathLaw M (row j) H) atTop (𝓝 Q)) :
    ∀ᵐ p : C(Icc 0 H, FiniteMeasure (Point d)) ∂(Q : Measure _),
      ∀ t, (p t : Measure (Point d)) ≤ A • M.prior + B • volume := by
  filter_upwards [ae_mem_recordPathLimit_support M hH row hlim,
    ae_recordPathConstraints_of_tendsto M H row hlim] with p hp hpath
  let T : Icc 0 H := ⟨H, hH, le_rfl⟩
  have hend := recordMeasure_le_on_support_of_tail M T htail row hr hlim hp
  exact fun t => (hpath.2 t T t.2.2).trans hend

/-- All mass-coordinate levels (including both endpoints) have zero limit mass
simultaneously for all times. This permits evaluating the null-level assertion at a
random quantile chosen from the limit path itself. -/
theorem ae_recordPathLimit_null_mass_levels (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    {A B : ℝ≥0} (htail : RecordEndpointTail M H A B) (row : ℕ → ℕ)
    (hr : Tendsto row atTop atTop) {Q : ProbabilityMeasure C(Icc 0 H, FiniteMeasure (Point d))}
    (hlim : Tendsto (fun j => recordPathLaw M (row j) H) atTop (𝓝 Q)) :
    ∀ᵐ p : C(Icc 0 H, FiniteMeasure (Point d)) ∂(Q : Measure _),
      ∀ (t : Icc 0 H) (u : ℝ), (p t : Measure (Point d)) {x | M.mass x = u} = 0 := by
  have hac : (volume : Measure (Point d)) ≪ M.prior :=
    withDensity_absolutelyContinuous' M.p_smooth.continuous.measurable.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (M.p_pos x)).ne')
  have hprior (u : ℝ) : M.prior (M.mass ⁻¹' {u}) = 0 := by
    rw [← Measure.map_apply M.continuous_mass.measurable (measurableSet_singleton u), M.map_mass]
    exact measure_singleton _
  filter_upwards [ae_recordPathLimit_le_prior_add_volume M hH htail row hr hlim] with p hp
  intro t u
  change (p t : Measure _) (M.mass ⁻¹' {u}) = 0
  apply le_antisymm _ bot_le
  exact ((hp t) (M.mass ⁻¹' {u})).trans_eq (by
    simp [Measure.add_apply, Measure.smul_apply, hprior u, hac (hprior u)])

end NestedSampling
