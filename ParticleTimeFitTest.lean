module

public import ParticleRandomRankAtomless
public import ParticleMeshLaw

/-! # Probability integral transform with a moving parameter

For a weakly continuous family of atomless laws on the line the upper tail
`(t, a) ↦ P a (t, ∞)` is jointly continuous. `time_fit_upper_continuous`
proves this by a sandwich between two fixed levels around `t`. Each fixed
level is a continuity set of the limiting law. `time_fit_upper_law` records
that the upper tail of an atomless law, evaluated at its own draw, is uniform
on the unit interval. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking
variable {A : Type} [MetricSpace A] [SecondCountableTopology A] [MeasurableSpace A]
  [BorelSpace A]

omit [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A] in
/-- The upper tail at a fixed level is continuous in the parameter. The
level is a continuity set because the limiting law has no atoms. -/
theorem time_fit_upper_level (P : A → ProbabilityMeasure ℝ) (hc : Continuous P)
    (hna : ∀ a, NullSingletonClass (P a : Measure ℝ)) (s : ℝ) :
    Continuous (fun a : A => (P a : Measure ℝ).real (Set.Ioi s)) := by
  rw [continuous_iff_continuousAt]
  intro a
  have := hna a
  have hf : (P a : Measure ℝ) (frontier (Ioi s)) = 0 := by
    rw [frontier_Ioi]
    exact measure_singleton s
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (hc.tendsto a) hf
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h

/-- An atomless law on the line gives arbitrarily small mass to a suitable
half-open interval around any point. -/
theorem time_fit_upper_window (Q : Measure ℝ) [IsProbabilityMeasure Q]
    [NullSingletonClass Q] (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s₁ s₂, s₁ < t ∧ t < s₂ ∧
      Q.real (Set.Ioi s₁) ≤ Q.real (Set.Ioi s₂) + ε := by
  have h0 : Q {t} < ENNReal.ofReal ε := by
    rw [measure_singleton]
    exact ENNReal.ofReal_pos.mpr hε
  obtain ⟨U,hU,hUo,hUε⟩ := Set.exists_isOpen_lt_of_lt ({t} : Set ℝ) _ h0
  have hmem : U ∈ 𝓝 t := hUo.mem_nhds (hU rfl)
  obtain ⟨l,u,⟨hl,hu⟩,hlu⟩ := mem_nhds_iff_exists_Ioo_subset.mp hmem
  refine ⟨(l + t) / 2, (t + u) / 2, by linarith, by linarith, ?_⟩
  have hsub : Ioi ((l + t) / 2) ⊆ U ∪ Ioi ((t + u) / 2) := by
    intro y hy
    by_cases h : (t + u) / 2 < y
    · exact Or.inr h
    · have hy' : (l + t) / 2 < y := hy
      exact Or.inl (hlu ⟨by linarith, by linarith [not_lt.mp h]⟩)
  have hUr : Q.real U ≤ ε := (ENNReal.toReal_lt_of_lt_ofReal hUε).le
  calc Q.real (Ioi ((l + t) / 2)) ≤ Q.real (U ∪ Ioi ((t + u) / 2)) :=
        measureReal_mono hsub
    _ ≤ Q.real U + Q.real (Ioi ((t + u) / 2)) := measureReal_union_le _ _
    _ ≤ Q.real (Ioi ((t + u) / 2)) + ε := by linarith

omit [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A] in
/-- Joint continuity of the upper tail in the level and the parameter for a
weakly continuous family of atomless laws on the line. -/
theorem time_fit_upper_continuous (P : A → ProbabilityMeasure ℝ) (hc : Continuous P)
    (hna : ∀ a, NullSingletonClass (P a : Measure ℝ)) :
    Continuous (fun z : ℝ × A => (P z.2 : Measure ℝ).real (Set.Ioi z.1)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t,a⟩
  have := hna a
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨s₁,s₂,h₁,h₂,hw⟩ :=
    time_fit_upper_window (P a : Measure ℝ) t (show 0 < ε / 3 by linarith)
  have hfst : ∀ᶠ z : ℝ × A in 𝓝 (t,a), z.1 ∈ Ioo s₁ s₂ :=
    (continuous_fst.tendsto (t,a)).eventually (Ioo_mem_nhds h₁ h₂)
  have hlev (s : ℝ) : ∀ᶠ z : ℝ × A in 𝓝 (t,a),
      dist ((P z.2 : Measure ℝ).real (Ioi s)) ((P a : Measure ℝ).real (Ioi s)) < ε / 3 :=
    Metric.tendsto_nhds.mp
      (((time_fit_upper_level P hc hna s).tendsto a).comp (continuous_snd.tendsto (t,a)))
      (ε / 3) (by linarith)
  filter_upwards [hfst, hlev s₁, hlev s₂] with z hz hz₁ hz₂
  rw [Real.dist_eq, abs_lt] at hz₁ hz₂ ⊢
  have hm₁ : (P z.2 : Measure ℝ).real (Ioi z.1) ≤ (P z.2 : Measure ℝ).real (Ioi s₁) :=
    measureReal_mono (Ioi_subset_Ioi hz.1.le)
  have hm₂ : (P z.2 : Measure ℝ).real (Ioi s₂) ≤ (P z.2 : Measure ℝ).real (Ioi z.1) :=
    measureReal_mono (Ioi_subset_Ioi hz.2.le)
  have hn₁ : (P a : Measure ℝ).real (Ioi t) ≤ (P a : Measure ℝ).real (Ioi s₁) :=
    measureReal_mono (Ioi_subset_Ioi h₁.le)
  have hn₂ : (P a : Measure ℝ).real (Ioi s₂) ≤ (P a : Measure ℝ).real (Ioi t) :=
    measureReal_mono (Ioi_subset_Ioi h₂.le)
  constructor <;> linarith [hz₁.1, hz₁.2, hz₂.1, hz₂.2]

/-- The upper tail of an atomless law on the line, evaluated at its own
draw, is uniform on the unit interval. -/
theorem time_fit_upper_law (Q : Measure ℝ) [IsProbabilityMeasure Q] [NullSingletonClass Q] :
    MeasurePreserving (fun t => Q.real (Set.Ioi t)) Q NestedSampling.unitDraw := by
  have : NullSingletonClass (Q.map (id : ℝ → ℝ)) := by
    rw [Measure.map_id]
    infer_instance
  exact RandomRank.scoreRank_preserving Q (L := id) measurable_id

end ParticleReview.Shrinking
