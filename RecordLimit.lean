module

public import RecordTightness
public import InitialEmpiricalCLT
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Topology.Metrizable.ContinuousMap

/-! # Properties inherited by weak limits of the historical record paths -/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Topology BoundedContinuousFunction
open scoped Topology ENNReal NNReal

namespace NestedSampling
variable {d : ℕ}

/-- The weak topology on finite physical measures is metrizable. Add a unit Dirac
before normalizing so the embedding is continuous even at the zero measure. -/
theorem pseudoMetrizable_finite_physical_measures :
    TopologicalSpace.PseudoMetrizableSpace (FiniteMeasure (Point d)) := by
  let δ := siteMeasure (0 : Point d)
  let shift (μ : FiniteMeasure (Point d)) := μ + δ
  let e (μ : FiniteMeasure (Point d)) := ((shift μ).normalize, (shift μ).mass)
  have hδ : δ.mass = 1 := by simp [δ, siteMeasure, FiniteMeasure.mass]
  have hne (μ : FiniteMeasure (Point d)) : shift μ ≠ 0 := by
    apply ((shift μ).mass_nonzero_iff).mp
    change (μ + δ) univ ≠ 0
    simp only [FiniteMeasure.coeFn_add, Pi.add_apply]
    change μ.mass + δ.mass ≠ 0
    rw [hδ]
    positivity
  have hshift : Continuous shift := continuous_id.add continuous_const
  have he : Continuous e := continuous_iff_continuousAt.mpr fun μ =>
    ((FiniteMeasure.tendsto_normalize_of_tendsto (hshift.tendsto μ) (hne μ)).prodMk_nhds
      ((hshift.tendsto μ).mass))
  apply Topology.IsInducing.pseudoMetrizableSpace (f := e)
  apply Topology.isInducing_iff_nhds.mpr
  intro μ
  apply le_antisymm (he.tendsto μ).le_comap
  let L := comap e (𝓝 (e μ))
  have ht : Tendsto e L (𝓝 (e μ)) := tendsto_comap
  have hpair : Tendsto (fun ν => ((shift ν).normalize, (shift ν).mass)) L
      (𝓝 ((shift μ).normalize, (shift μ).mass)) := ht
  have h := (FiniteMeasure.tendsto_normalize_iff_tendsto (μs := shift) (F := L)
    (hne μ)).mp ((Prod.tendsto_iff _ _).mp hpair)
  change Tendsto id L (𝓝 μ)
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have hf := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp h f
  have hadd (ν : FiniteMeasure (Point d)) : (∫ x, f x ∂(shift ν : Measure (Point d))) =
      (∫ x, f x ∂(ν : Measure (Point d))) + ∫ x, f x ∂(δ : Measure (Point d)) :=
    integral_add_measure (f.integrable _) (f.integrable _)
  simpa only [hadd, add_sub_cancel_right, id_eq] using
    hf.sub (tendsto_const_nhds (x := ∫ x, f x ∂(δ : Measure (Point d))))

/-- A continuous-path probability law for each row of the actual sampler. -/
def recordPathLaw (M : Model d) (n : ℕ) (H : ℝ) :
    ProbabilityMeasure C(Icc 0 H, FiniteMeasure (Point d)) :=
  ⟨(runLaw M.toSamplerData n).map (fun ω => recordMeasurePath M n ω H),
    (Measure.isProbabilityMeasure_map_iff (measurable_recordMeasurePath M n H).aemeasurable).mpr inferInstance⟩

private theorem physical_measure_le_iff_test (μ ν : FiniteMeasure (Point d)) :
    (μ : Measure (Point d)) ≤ ν ↔ ∀ f : Point d →ᵇ ℝ≥0,
      (∫⁻ x, f x ∂(μ : Measure (Point d))) ≤ ∫⁻ x, f x ∂(ν : Measure (Point d)) := by
  constructor
  · intro h f
    exact lintegral_mono' h le_rfl
  · intro h
    apply Measure.le_iff.mpr
    intro s hs
    rw [hs.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top (μ : Measure _) s)]
    refine iSup_le fun K => iSup_le fun hKs => iSup_le fun hK => ?_
    have hF := hK.isClosed
    exact (le_of_tendsto_of_tendsto'
      (HasOuterApproxClosed.tendsto_lintegral_apprSeq hF (μ : Measure _))
      (HasOuterApproxClosed.tendsto_lintegral_apprSeq hF (ν : Measure _))
      (fun j => h (hF.apprSeq j))).trans ((ν : Measure _).mono hKs)

/-- These path constraints express monotonicity of the physical measure and its
exact mass at every observation time. -/
def recordPathConstraints (H : ℝ) : Set C(Icc 0 H, FiniteMeasure (Point d)) :=
  {p | (∀ t, ((p t).mass : ℝ) = 1 + (t : ℝ)) ∧
    ∀ (s t : Icc 0 H), s ≤ t → (p s : Measure (Point d)) ≤ (p t : Measure (Point d))}

theorem isClosed_recordPathConstraints (H : ℝ) :
    IsClosed (recordPathConstraints (d := d) H) := by
  unfold recordPathConstraints
  simp only [physical_measure_le_iff_test, ofPred_and, ofPred_forall]
  apply IsClosed.inter
  · exact isClosed_iInter fun t => isClosed_eq
      (NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass.comp
        (continuous_eval_const t))) continuous_const
  · exact isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun _ =>
      isClosed_iInter fun f => isClosed_le
        ((FiniteMeasure.continuous_lintegral_boundedContinuousFunction f).comp
          (continuous_eval_const s))
        ((FiniteMeasure.continuous_lintegral_boundedContinuousFunction f).comp
          (continuous_eval_const t))

theorem recordMeasurePath_mem_constraints (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    (H : ℝ) : recordMeasurePath M n ω H ∈ recordPathConstraints H := by
  constructor
  · intro t
    change ((recordMeasureAt M n ω t univ : ℝ≥0) : ℝ) = _
    rw [recordMeasureAt_apply M n ω t.2.1, indicator_univ]
    change recordAt M n ω t (fun _ => 1) = _
    simp [recordAt_const]
  · intro s t hst
    apply Measure.le_iff.mpr
    intro A hA
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
    change ((recordMeasureAt M n ω s A : ℝ≥0) : ℝ) ≤ ((recordMeasureAt M n ω t A : ℝ≥0) : ℝ)
    rw [recordMeasureAt_apply M n ω s.2.1, recordMeasureAt_apply M n ω t.2.1]
    exact recordAt_mono_time M n ω s.2.1 hst (Set.indicator_nonneg fun _ _ => zero_le_one)

/-- Every weak subsequential limit has increasing physical measures and total mass
1+t on one full-probability event simultaneously in both times and all Borel sets. -/
theorem ae_recordPathConstraints_of_tendsto (M : Model d) (H : ℝ) (row : ℕ → ℕ)
    {Q : ProbabilityMeasure C(Icc 0 H, FiniteMeasure (Point d))}
    (hlim : Tendsto (fun j => recordPathLaw M (row j) H) atTop (𝓝 Q)) :
    ∀ᵐ p ∂(Q : Measure _), p ∈ recordPathConstraints (d := d) H := by
  have : TopologicalSpace.PseudoMetrizableSpace (FiniteMeasure (Point d)) :=
    pseudoMetrizable_finite_physical_measures
  have hc := isClosed_recordPathConstraints (d := d) H
  have hrow (j : ℕ) : (recordPathLaw M (row j) H : Measure _) (recordPathConstraints (d := d) H) = 1 := by
    change (runLaw M.toSamplerData _).map _ _ = _
    rw [Measure.map_apply (measurable_recordMeasurePath M _ H) hc.measurableSet]
    have hu : (fun ω => recordMeasurePath M (row j) ω H) ⁻¹' recordPathConstraints H = univ :=
      eq_univ_iff_forall.mpr fun ω => recordMeasurePath_mem_constraints M _ ω H
    rw [hu, measure_univ]
  have h := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim hc
  simp only [hrow, limsup_const] at h
  exact (mem_ae_iff_prob_eq_one hc.measurableSet).mpr (le_antisymm prob_le_one h)

private theorem recordAt_grid (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    (j : ℕ) (f : Point d → ℝ) :
    recordAt M n ω (j / population n) f = recordMean M n ω j f := by
  have hN : population n ≠ 0 := by unfold population; positivity
  have heq : population n * (j / population n) = j := by field_simp
  simp [recordAt, completed, heq]

/-- Every weak path-law limit obeys the prior bound in expectation on fixed
nonnegative bounded continuous tests, at each time in the horizon. -/
theorem lintegral_recordPathLimit_le (M : Model d) {H : ℝ} (hH : 0 ≤ H) (row : ℕ → ℕ)
    {Q : ProbabilityMeasure C(Icc 0 H, FiniteMeasure (Point d))}
    (hlim : Tendsto (fun j => recordPathLaw M (row j) H) atTop (𝓝 Q))
    (t : Icc 0 H) (f : Point d →ᵇ ℝ) (hf : 0 ≤ f) :
    (∫⁻ p : C(Icc 0 H, FiniteMeasure (Point d)), ENNReal.ofReal (∫ x, f x ∂(p t : Measure (Point d))) ∂(Q : Measure _)) ≤
      ENNReal.ofReal (Real.exp ((2 : ℝ)^M.T * (2*H+1)) * ∫ x, f x ∂M.prior) := by
  have : TopologicalSpace.PseudoMetrizableSpace (FiniteMeasure (Point d)) :=
    pseudoMetrizable_finite_physical_measures
  let F (p : C(Icc 0 H, FiniteMeasure (Point d))) := ∫ x, f x ∂(p t : Measure (Point d))
  have hc : Continuous F := (FiniteMeasure.continuous_integral_boundedContinuousFunction f).comp
    (continuous_eval_const t)
  have hp : 0 ≤ F := fun _ => integral_nonneg hf
  apply (lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    hc hp (fun G hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hG)).trans
  apply liminf_le_of_frequently_le' (Eventually.frequently (Eventually.of_forall ?_))
  intro j
  let n := row j
  let J := ⌈population n * H⌉₊
  have hN : 0 < population n := by unfold population; positivity
  have htJ : (t : ℝ) ≤ J / population n :=
    (le_div_iff₀ hN).mpr (by rw [mul_comm]; exact
      (mul_le_mul_of_nonneg_left t.2.2 hN.le).trans (Nat.le_ceil _))
  have hb (x : Point d) : |f x| ≤ ‖f‖ := by simpa using f.norm_coe_le_norm x
  change (∫⁻ p, ENNReal.ofReal (F p) ∂((runLaw M.toSamplerData n).map
    (fun ω => recordMeasurePath M n ω H))) ≤ _
  have hF : Measurable (fun p => ENNReal.ofReal (F p)) := ENNReal.measurable_ofReal.comp hc.measurable
  rw [lintegral_map hF (measurable_recordMeasurePath M n H)]
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (recordMean M n ω J f) ∂runLaw M.toSamplerData n := by
      apply lintegral_mono
      intro ω
      apply ENNReal.ofReal_le_ofReal
      change (∫ x, f x ∂(recordMeasureAt M n ω t : Measure (Point d))) ≤ _
      rw [integral_recordMeasureAt M n ω t.2.1, ← recordAt_grid M n ω J f]
      exact recordAt_mono_time M n ω t.2.1 htJ hf
    _ = ENNReal.ofReal (∫ ω, recordMean M n ω J f ∂runLaw M.toSamplerData n) :=
      (ofReal_integral_eq_lintegral_ofReal (integrable_recordMean M n J f.continuous.measurable hb)
        (ae_of_all _ fun ω => recordMean_nonneg M n ω J hf)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (integral_recordMean_le_horizon M n J hH le_rfl
      f.continuous.measurable hf hb)

private theorem ae_initial_integral (M : Model d) {H : ℝ} (hH : 0 ≤ H) (row : ℕ → ℕ)
    (hr : Tendsto row atTop atTop) {Q : ProbabilityMeasure C(Icc 0 H, FiniteMeasure (Point d))}
    (hlim : Tendsto (fun j => recordPathLaw M (row j) H) atTop (𝓝 Q)) (f : Point d →ᵇ ℝ) :
    ∀ᵐ p : C(Icc 0 H, FiniteMeasure (Point d)) ∂(Q : Measure _),
      (∫ x, f x ∂(p ⟨0, le_rfl, hH⟩ : Measure (Point d))) = ∫ x, f x ∂M.prior := by
  have : TopologicalSpace.PseudoMetrizableSpace (FiniteMeasure (Point d)) :=
    pseudoMetrizable_finite_physical_measures
  let t : Icc 0 H := ⟨0, le_rfl, hH⟩
  let v := ∫ x, f x ∂M.prior
  let V (p : C(Icc 0 H, FiniteMeasure (Point d))) := ∫ x, f x ∂(p t : Measure (Point d))
  have hc : Continuous V := (FiniteMeasure.continuous_integral_boundedContinuousFunction f).comp
    (continuous_eval_const t)
  have htail {ε : ℝ} (hε : 0 < ε) : ∀ᵐ p ∂(Q : Measure _), |V p - v| ≤ ε := by
    let G := {p | ε < |V p - v|}
    have hG : IsOpen G := isOpen_lt continuous_const ((hc.sub continuous_const).abs)
    have hm (n : ℕ) : (recordPathLaw M n H : Measure _) G ≤ runLaw M.toSamplerData n
        {ω | ε ≤ |liveMean M.toSamplerData n ω 0 f - v|} := by
      change ((runLaw M.toSamplerData n).map _) G ≤ _
      rw [Measure.map_apply (measurable_recordMeasurePath M n H) hG.measurableSet]
      apply measure_mono
      intro ω hω
      change ε < |(∫ x, f x ∂(recordMeasureAt M n ω 0 : Measure (Point d))) - v| at hω
      simpa [integral_recordMeasureAt M n ω le_rfl, recordAt, completed, recordMean] using hω.le
    have h₀ := (initial_liveMean_lln M.toSamplerData f.continuous.measurable
      (f.integrable _) hε).comp hr
    have hq := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hG
    have hz : (Q : Measure _) G = 0 := le_antisymm (hq.trans ((liminf_le_liminf
      (Eventually.of_forall (fun j => hm (row j)))).trans_eq h₀.liminf_eq)) bot_le
    simpa only [ae_iff, not_le] using hz
  have hseq (j : ℕ) := htail (ε := 1 / ((j : ℝ) + 1)) (by positivity)
  filter_upwards [ae_all_iff.mpr hseq] with p hp
  change V p = v
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  exact le_antisymm (le_of_not_gt fun hpos =>
    let ⟨j, hj⟩ := exists_nat_one_div_lt hpos
    (not_lt_of_ge (hp j)) hj) (abs_nonneg _)

/-- Along rows tending to infinity, the initial physical measure in every weak
path-law limit equals the prior almost surely, simultaneously on all Borel sets. -/
theorem ae_recordPathLimit_initial (M : Model d) {H : ℝ} (hH : 0 ≤ H) (row : ℕ → ℕ)
    (hr : Tendsto row atTop atTop) {Q : ProbabilityMeasure C(Icc 0 H, FiniteMeasure (Point d))}
    (hlim : Tendsto (fun j => recordPathLaw M (row j) H) atTop (𝓝 Q)) :
    ∀ᵐ p : C(Icc 0 H, FiniteMeasure (Point d)) ∂(Q : Measure _),
      (p ⟨0, le_rfl, hH⟩ : Measure (Point d)) = M.prior := by
  let t : Icc 0 H := ⟨0, le_rfl, hH⟩
  let π : FiniteMeasure (Point d) := ⟨M.prior, inferInstance⟩
  have : TopologicalSpace.PseudoMetrizableSpace (FiniteMeasure (Point d)) :=
    pseudoMetrizable_finite_physical_measures
  let : MetricSpace (FiniteMeasure (Point d)) := TopologicalSpace.metrizableSpaceMetric _
  have ht : Tendsto (fun p : C(Icc 0 H, FiniteMeasure (Point d)) => p t)
      (ae (Q : Measure _)) (𝓝 π) :=
    FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f =>
      tendsto_nhds_of_eventually_eq (ae_initial_integral M hH row hr hlim f)
  have hd (j : ℕ) : ∀ᵐ p : C(Icc 0 H, FiniteMeasure (Point d)) ∂(Q : Measure _), dist (p t) π < 1 / ((j : ℝ) + 1) :=
    ht (Metric.ball_mem_nhds π (show 0 < 1 / ((j : ℝ) + 1) by positivity))
  filter_upwards [ae_all_iff.mpr hd] with p hp
  have heq : p t = π := dist_eq_zero.mp (le_antisymm
    (le_of_not_gt fun hpos =>
      let ⟨j, hj⟩ := exists_nat_one_div_lt hpos
      (lt_asymm (hp j) hj)) dist_nonneg)
  exact congrArg FiniteMeasure.toMeasure heq

end NestedSampling
