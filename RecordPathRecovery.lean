module

public import LimitAdmissibility

/-! # Recovering physical runs near a weak record-law limit -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NestedSampling
variable {d : ℕ}

/-- The deterministic historical measure as a continuous path in the weak topology. -/
def fluidRecordPath (M : Model d) {H : ℝ} (hH : 0 ≤ H) :
    C(ClockInterval H, FiniteMeasure (Point d)) :=
  ⟨fun t => ⟨fluidRecordLaw M t, inferInstance⟩,
    FiniteMeasure.continuous_iff_forall_continuous_integral.mpr
      (continuous_integral_fluidRecordLaw M hH)⟩

/-- In every neighborhood of a support path there are physical runs with any
specified vanishing scalar residual and any almost-sure row property. The
chosen rows tend to infinity and the residual tends to zero along these runs. -/
theorem exists_runs_tendsto_of_mem_recordPathLimit_support
    (M : Model d) {H : ℝ} (row : ℕ → ℕ) (hr : Tendsto row atTop atTop)
    {Q : ProbabilityMeasure C(ClockInterval H, FiniteMeasure (Point d))}
    (hlim : Tendsto (fun j => recordPathLaw M (row j) H) atTop (𝓝 Q))
    {p : C(ClockInterval H, FiniteMeasure (Point d))} (hp : p ∈ (Q : Measure _).support)
    (good : ∀ n, Noise M.toSamplerData n → Prop)
    (hg : ∀ n, ∀ᵐ ω ∂runLaw M.toSamplerData n, good n ω)
    (err : ∀ n, Noise M.toSamplerData n → ℝ)
    (he : ∀ ε > 0, Tendsto (fun n => runLaw M.toSamplerData n {ω | ε ≤ |err n ω|})
      atTop (𝓝 0)) :
    ∃ (n : ℕ → ℕ) (ω : ∀ i, Noise M.toSamplerData (n i)),
      Tendsto n atTop atTop ∧
      Tendsto (fun i => recordMeasurePath M (n i) (ω i) H) atTop (𝓝 p) ∧
      (∀ i, good (n i) (ω i)) ∧ Tendsto (fun i => err (n i) (ω i)) atTop (𝓝 0) := by
  have : TopologicalSpace.PseudoMetrizableSpace (FiniteMeasure (Point d)) :=
    pseudoMetrizable_finite_physical_measures
  let : MetricSpace C(ClockInterval H, FiniteMeasure (Point d)) :=
    TopologicalSpace.metrizableSpaceMetric _
  obtain ⟨δ, -, hδ, hδlim⟩ : ∃ δ : ℕ → ℝ, StrictAnti δ ∧ (∀ i, 0 < δ i) ∧
      Tendsto δ atTop (𝓝 0) := exists_seq_strictAnti_tendsto 0
  have pick (i : ℕ) : ∃ n ≥ i, ∃ ω : Noise M.toSamplerData n,
      dist (recordMeasurePath M n ω H) p < δ i ∧ good n ω ∧ |err n ω| < δ i := by
    let B := Metric.ball p (δ i)
    have hB : IsOpen B := Metric.isOpen_ball
    have hpos : 0 < (Q : Measure _) B := (Measure.mem_support_iff_forall _).mp hp
      B (Metric.ball_mem_nhds p (hδ i))
    obtain ⟨c, hc, hcB⟩ := exists_between hpos
    have hmass := eventually_lt_of_lt_liminf
      (hcB.trans_le (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hB))
    have ht := ((he (δ i) (hδ i)).comp hr).eventually_lt_const hc
    obtain ⟨j, hj, hsmall, hn⟩ := (hmass.and (ht.and (hr.eventually_ge_atTop i))).exists
    let n := row j
    let μ := runLaw M.toSamplerData n
    let A := (fun ω => recordMeasurePath M n ω H) ⁻¹' B
    have hbig : c < μ A := by
      change c < (runLaw M.toSamplerData n) A
      change c < (runLaw M.toSamplerData n).map _ B at hj
      rwa [Measure.map_apply (measurable_recordMeasurePath M n H) hB.measurableSet] at hj
    refine ⟨n, hn, ?_⟩
    by_contra! h
    have hsub : A ≤ᵐ[μ] {ω | δ i ≤ |err n ω|} := (hg n).mono fun ω hgood hA =>
      h ω hA hgood
    exact (not_lt_of_ge (measure_mono_ae hsub)) (hsmall.trans hbig)
  choose n hn ω hw hg' he' using pick
  refine ⟨n, ω, tendsto_atTop_mono hn tendsto_id, ?_, hg', ?_⟩
  · exact tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun i => (hw i).le) hδlim)
  · apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [Real.dist_eq, sub_zero] using
      squeeze_zero (fun i => abs_nonneg (err (n i) (ω i))) (fun i => (he' i).le) hδlim

end NestedSampling
