module

public import LiveTrimLimit
public import ParticleRecordLLN

/-! # Uniform laws of large numbers for completed particle observables -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace NestedSampling
variable {d : ℕ}

/-- A pathwise implication on physical runs with the almost sure tie property
transfers concentration of record paths to vanishing outer probability. -/
theorem record_concentration_transfer (M : Model d) {H : ℝ}
    (p : C(ClockInterval H, FiniteMeasure (Point d)))
    (hc : ∀ U, IsOpen U → p ∈ U → Tendsto (fun n => runLaw M.toSamplerData n
      {ω | recordMeasurePath M n ω H ∉ U}) atTop (𝓝 0))
    (bad : ∀ n, Set (Noise M.toSamplerData n))
    (hs : ∀ (row : ℕ → ℕ), Tendsto row atTop atTop → ∀ (ω : ∀ i, Noise M.toSamplerData (row i)),
      Tendsto (fun i => recordMeasurePath M (row i) (ω i) H) atTop (𝓝 p) →
      (∀ i k, InjOn M.mass (recordedSites M.toSamplerData (row i) (ω i) k)) →
      ∀ᶠ i in atTop, ω i ∉ bad (row i)) :
    Tendsto (fun n => runLaw M.toSamplerData n (bad n)) atTop (𝓝 0) := by
  have : TopologicalSpace.PseudoMetrizableSpace (FiniteMeasure (Point d)) :=
    pseudoMetrizable_finite_physical_measures
  let : MetricSpace C(ClockInterval H, FiniteMeasure (Point d)) :=
    TopologicalSpace.metrizableSpaceMetric _
  obtain ⟨δ, -, hδ, hδlim⟩ : ∃ δ : ℕ → ℝ, StrictAnti δ ∧ (∀ i, 0 < δ i) ∧
      Tendsto δ atTop (𝓝 0) := exists_seq_strictAnti_tendsto 0
  have localize : ∃ i, ∀ n ≥ i, ∀ ω : Noise M.toSamplerData n,
      (∀ k, InjOn M.mass (recordedSites M.toSamplerData n ω k)) →
      dist (recordMeasurePath M n ω H) p < δ i → ω ∉ bad n := by
    by_contra! h
    choose n hn ω hinj hd hb using h
    have hr : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
    have hp := tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun i => dist_nonneg (x := recordMeasurePath M (n i) (ω i) H) (y := p))
        (fun i => (hd i).le) hδlim)
    obtain ⟨i, hi⟩ := (hs n hr ω hp hinj).exists
    exact hi (hb i)
  obtain ⟨i, hi⟩ := localize
  have hle : ∀ᶠ n in atTop, runLaw M.toSamplerData n (bad n) ≤
      runLaw M.toSamplerData n {ω | recordMeasurePath M n ω H ∉ Metric.ball p (δ i)} := by
    filter_upwards [eventually_ge_atTop i] with n hn
    apply measure_mono_ae
    filter_upwards [ae_injOn_mass_recordedSites M n] with ω hω
    exact fun hb hdist => hi n hn ω hω hdist hb
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hc _ Metric.isOpen_ball (Metric.mem_ball_self (hδ i))) (Eventually.of_forall fun _ => bot_le) hle

/-- Uniform convergence in row probability for the current cutoff and the
completed live mean on any fixed bounded continuous test, jointly. -/
theorem cutoff_liveMean_uniform_lln_of_record_concentration (M : Model d) {H : ℝ}
    (p : C(ClockInterval H, FiniteMeasure (Point d))) (q : C(ClockInterval H, Icc (0 : ℝ) 1))
    (hc : ∀ U, IsOpen U → p ∈ U → Tendsto (fun n => runLaw M.toSamplerData n
      {ω | recordMeasurePath M n ω H ∉ U}) atTop (𝓝 0))
    (hdom : ∀ t, M.prior ≤ (p t : Measure (Point d)))
    (hz : ∀ t (a : Icc (0 : ℝ) 1), (p t : Measure (Point d)) {x | M.mass x = a} = 0)
    (hunit : ∀ t, (p t : Measure (Point d)).real {x | M.mass x < q t} = 1)
    (f : Point d →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ∃ t : ClockInterval H,
      ε ≤ |(q t : ℝ) - currentMass M n ω (completed n t)| ∨
      ε ≤ |(∫ x in {x | M.mass x < q t}, f x ∂(p t : Measure _)) -
        liveMean M.toSamplerData n ω (completed n t) f|}) atTop (𝓝 0) := by
  apply record_concentration_transfer M p hc
  intro row hr ω hp hinj
  have hcut := (tendstoUniformly_currentMass_and_level_atoms M row ω hp hdom hz hunit).1
  have hlive := tendstoUniformly_liveMean_of_diffuse_recordPath M row hr ω hp hdom hz hunit hinj f
  filter_upwards [Metric.tendstoUniformly_iff.mp hcut ε hε,
    Metric.tendstoUniformly_iff.mp hlive ε hε] with i hi hj
  rintro ⟨t, h | h⟩
  · exact (not_lt_of_ge h) (hi t)
  · exact (not_lt_of_ge h) (hj t)

private theorem previousEventTime_bounds (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    let s := ((completed n t - 1 : ℕ) : ℝ) / population n
    0 ≤ s ∧ s ≤ t ∧ t - s ≤ 2 / population n ∧ completed n s = completed n t - 1 := by
  let k := completed n t
  have hN : 0 < population n := by unfold population; positivity
  have hl : (k : ℝ) ≤ population n * t := Nat.floor_le (mul_nonneg hN.le ht)
  have hu : population n * t < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hs : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le _ _
  have hs' : (k : ℝ) ≤ ((k - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show k ≤ k - 1 + 1 by omega)
  refine ⟨div_nonneg (Nat.cast_nonneg _) hN.le, (div_le_iff₀ hN).2 ?_, ?_, ?_⟩
  · simpa [mul_comm] using hs.trans hl
  · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hN]
    change t * population n ≤ 2 + ((k - 1 : ℕ) : ℝ)
    linarith only [hu, hs', mul_comm t (population n)]
  · change ⌊population n * (((k-1 : ℕ) : ℝ) / population n)⌋₊ = k - 1
    rw [show population n * (((k-1 : ℕ) : ℝ) / population n) = ((k-1 : ℕ) : ℝ) by field_simp]
    exact Nat.floor_natCast _

/-- A one-event lag preserves the uniform cutoff limit, including times before
the first replacement where the revealed mass is exactly one. -/
theorem tendstoUniformly_revealedMass_of_currentMass (M : Model d) {H : ℝ}
    (row : ℕ → ℕ) (hr : Tendsto row atTop atTop) (ω : ∀ i, Noise M.toSamplerData (row i))
    (q : C(ClockInterval H, ℝ)) (hq₀ : ∀ t : ClockInterval H, (t : ℝ) = 0 → q t = 1)
    (hc : TendstoUniformly (fun i (t : ClockInterval H) =>
      currentMass M (row i) (ω i) (completed (row i) t)) q atTop) :
    TendstoUniformly (fun i (t : ClockInterval H) =>
      revealedMass M (row i) (ω i) (completed (row i) t)) q atTop := by
  have hsmall : Tendsto (fun i => 2 / population (row i)) atTop (𝓝 0) :=
    (Filter.Tendsto.const_div_atTop (tendsto_atTop_add_const_right atTop (2 : ℝ)
      tendsto_natCast_atTop_atTop) _).comp hr
  rw [Metric.tendstoUniformly_iff] at hc ⊢
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous q.continuous) (ε/2) (half_pos hε)
  filter_upwards [hc (ε/2) (half_pos hε), hsmall.eventually_lt_const hδ] with i hi hδi
  intro t
  let n := row i
  let k := completed n t
  obtain ⟨hs, hst, hdist, hk⟩ := previousEventTime_bounds n t.2.1
  let s : ClockInterval H := ⟨((k-1 : ℕ) : ℝ)/population n, hs, hst.trans t.2.2⟩
  have hnear : dist t s < δ := by
    change |(t : ℝ) - ((k-1 : ℕ) : ℝ)/population n| < δ
    rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact hdist.trans_lt hδi
  have hqt := hd hnear
  cases hk' : k with
  | zero =>
    have hs0 : (s : ℝ) = 0 := by simp [s, hk']
    have hrev : revealedMass M n (ω i) k = 1 := by simp [hk', revealedMass]
    change dist (q t) (revealedMass M n (ω i) k) < ε
    rw [hrev, ← hq₀ s hs0]
    exact hqt.trans (half_lt_self hε)
  | succ m =>
    have hsm : completed n s = m := by
      change completed n s = k - 1 at hk
      simpa only [hk', Nat.add_sub_cancel] using hk
    change dist (q t) (revealedMass M n (ω i) k) < ε
    rw [hk', ProofPlan.revealedMass_succ M M.likelihood_lt_iff_mass_lt, ← hsm]
    exact (dist_triangle _ (q s) _).trans_lt ((add_lt_add hqt (hi s)).trans_eq (add_halves ε))

/-- The negative logarithm preserves uniform convergence to a continuous
strictly positive cutoff on a compact physical horizon. -/
theorem tendstoUniformly_neg_log_cutoff {H : ℝ} {a : ℕ → ClockInterval H → ℝ}
    {q : C(ClockInterval H, ℝ)} (hc : TendstoUniformly a q atTop) (hq : ∀ t, 0 < q t) :
    TendstoUniformly (fun i t => -Real.log (a i t)) (fun t => -Real.log (q t)) atTop := by
  rw [← tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace,
    tendstoLocallyUniformly_iff_forall_tendsto]
  intro t
  let L := (atTop : Filter ℕ) ×ˢ 𝓝 t
  have ht : Tendsto (fun z : ℕ × ClockInterval H => z.2) L (𝓝 t) := tendsto_snd
  have hqc := (q.continuous.tendsto t).comp ht
  have hu : TendstoUniformly (fun z : ℕ × ClockInterval H => a z.1) q L :=
    fun U hU => tendsto_fst.eventually (hc U hU)
  have h₁ := ((Real.continuousAt_log (hq t).ne').tendsto.comp hqc).neg
  have h₂ := ((Real.continuousAt_log (hq t).ne').tendsto.comp
    (hu.tendsto_comp q.continuous.continuousAt ht)).neg
  exact (h₁.prodMk_nhds h₂).mono_right (nhds_le_uniformity _)

/-- Both likelihood-mass cutoffs, their log clocks, and the post-replacement
live mean converge jointly in row probability, uniformly over each finite horizon. -/
theorem particleObservableLLN (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    (f : Point d →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ∃ t : ClockInterval H,
      let k := completed n t
      ε ≤ |r t - currentMass M n ω k| ∨ ε ≤ |r t - revealedMass M n ω k| ∨
      ε ≤ |t - (-Real.log (currentMass M n ω k))| ∨
      ε ≤ |t - (-Real.log (revealedMass M n ω k))| ∨
      ε ≤ |fluidLiveMean M t f - liveMean M.toSamplerData n ω k f|}) atTop (𝓝 0) := by
  let p := fluidRecordPath M hH
  let q := fluidCutoffPath H
  let level : C(ClockInterval H, ℝ) := ⟨fun t => q t, continuous_subtype_val.comp q.continuous⟩
  have hdom (t : ClockInterval H) : M.prior ≤ (p t : Measure _) := prior_le_fluidRecordLaw M t.2.1
  have hz (t : ClockInterval H) (a : Icc (0 : ℝ) 1) : (p t : Measure _) {x | M.mass x = a} = 0 := by
    let := nullSingleton_fluidRecordLaw_mass M t
    change (fluidRecordLaw M t) (M.mass ⁻¹' {(a : ℝ)}) = 0
    simpa only [Measure.map_apply M.measurable_mass (measurableSet_singleton (a : ℝ))] using
      (measure_singleton (μ := (fluidRecordLaw M t).map M.mass) (a : ℝ))
  have hu := fluidRecordPath_cut_mass M hH
  have hm (t : ClockInterval H) :
      (∫ x in {x | M.mass x < q t}, f x ∂(p t : Measure _)) = fluidLiveMean M t f :=
    fluidRecordPath_integral_cut M hH t f
  apply record_concentration_transfer M p (fluidRecordPath_concentration M hH)
  intro row hr ω hp hinj
  have hcur := (tendstoUniformly_currentMass_and_level_atoms M row ω hp hdom hz hu).1
  have hrev := tendstoUniformly_revealedMass_of_currentMass M row hr ω level
    (fun t ht => by change r t = 1; simp [r, ht]) hcur
  have hlog := tendstoUniformly_neg_log_cutoff (q := level) hcur (fun t => Real.exp_pos _)
  have hlog' := tendstoUniformly_neg_log_cutoff hrev (fun t => Real.exp_pos _)
  have hl := tendstoUniformly_liveMean_of_diffuse_recordPath M row hr ω hp hdom hz hu hinj f
  have he (t : ClockInterval H) : -Real.log (level t) = t := by
    change -Real.log (Real.exp _) = _; simp
  filter_upwards [Metric.tendstoUniformly_iff.mp hcur ε hε, Metric.tendstoUniformly_iff.mp hrev ε hε,
    Metric.tendstoUniformly_iff.mp hlog ε hε, Metric.tendstoUniformly_iff.mp hlog' ε hε,
    Metric.tendstoUniformly_iff.mp hl ε hε] with i h₁ h₂ h₃ h₄ h₅
  rintro ⟨t, hb⟩
  rcases hb with hb | hb | hb | hb | hb
  · exact (not_lt_of_ge hb) (h₁ t)
  · exact (not_lt_of_ge hb) (h₂ t)
  · exact (not_lt_of_ge hb) (by simpa only [he, Real.dist_eq] using h₃ t)
  · exact (not_lt_of_ge hb) (by simpa only [he, Real.dist_eq] using h₄ t)
  · rw [← hm t] at hb
    exact (not_lt_of_ge hb) (h₅ t)

end NestedSampling
