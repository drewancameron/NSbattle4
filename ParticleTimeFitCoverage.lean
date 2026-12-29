module

public import ParticleTimeFitPivot

/-! # Inverting the upper-tail pivot for time

On each row the fitted law stays fixed as the proposed crossing varies.
The accepted crossing times form an interval. Coverage follows from the
uniform limit, including when a probability threshold is zero or one. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ} {α β : ℝ}

/-- The fitted parameters stay fixed as the candidate crossing varies. -/
theorem mesh_fit_antitone (δ : ℕ → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n)
    (z : ℝ × ℝ × ℝ) :
    Antitone (fun s : ℝ => (meshFitLaw M z : Measure ℝ).real
      (Ioi ((population n)^peakExponent M * (s - firstHitTime M (δ n) n ω)))) := by
  intro a b hab
  have hn : 0 ≤ population n := by unfold population; positivity
  exact measureReal_mono (Ioi_subset_Ioi
    (mul_le_mul_of_nonneg_left (sub_le_sub hab le_rfl) (Real.rpow_nonneg hn _)))

/-- Increasing the proposed crossing time cannot increase the fitted tail. -/
theorem mesh_time_upper_antitone (δ : ℕ → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    Antitone (fun s : ℝ => meshTimeUpper M δ (fun _ => s) n ω) :=
  mesh_fit_antitone M δ n ω (timeFitEstimate M δ n ω)

/-- Every time between two accepted times is accepted on that same stream. -/
theorem mesh_time_upper_interval (δ : ℕ → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (α β : ℝ) :
    OrdConnected {s : ℝ | meshTimeUpper M δ (fun _ => s) n ω ∈ Icc α β} := by
  have h := mesh_time_upper_antitone M δ n ω
  refine ⟨?_⟩
  intro a ha b hb s hs
  exact ⟨hb.1.trans (h hs.2), (h hs.1).trans ha.2⟩

/-- The interval includes its finite endpoints whenever the fitted law
is atomless. -/
theorem mesh_time_upper_closed (hdim : 4*M.b ≤ (d:ℝ)) (δ : ℕ → ℝ)
    (n : ℕ) (ω : Noise M.toSamplerData n) (α β : ℝ) :
    IsClosed {s : ℝ | meshTimeUpper M δ (fun _ => s) n ω ∈ Icc α β} := by
  have hc : Continuous (fun s : ℝ => meshTimeUpper M δ (fun _ => s) n ω) :=
    (meshTimeUpper_continuous M hdim).comp
      ((continuous_const.mul (continuous_id'.sub continuous_const)).prodMk continuous_const)
  exact isClosed_Icc.preimage hc

/-- Closed probability intervals, including boundary or coincident
thresholds, are continuity sets of the uniform limit. -/
theorem unit_draw_coverage {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : ∀ n, Ω n → ℝ} (hm : ∀ n, Measurable (X n))
    (h : TendstoInDistribution X atTop id P unitDraw)
    (hα : 0 ≤ α) (hab : α ≤ β) (hβ : β ≤ 1) :
    Tendsto (fun n => (P n).real
      {ω | X n ω ∈ Icc α β}) atTop (𝓝 (β - α)) := by
  have hf : (unitDraw.map id) (frontier (Icc α β)) = 0 := by
    rw [Measure.map_id, frontier_Icc hab, unitDraw]
    exact (Set.finite_singleton β |>.insert α).countable.measure_zero _
  have hu : unitDraw.real (Icc α β) = β - α := by
    rw [unitDraw, restrict_Ioo_eq_restrict_Icc, measureReal_restrict_apply measurableSet_Icc,
      inter_eq_left.mpr (Icc_subset_Icc hα hβ), Real.volume_real_Icc_of_le hab]
  have hp := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h.tendsto hf
  change Tendsto (fun n => (P n).map (X n) (Icc α β))
    atTop (𝓝 ((unitDraw.map id) (Icc α β))) at hp
  rw [Measure.map_id] at hp
  rw [← hu]
  refine ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hp).congr fun n => ?_
  rw [Function.comp_apply, Measure.map_apply (hm n) measurableSet_Icc]
  rfl

/-- The probability of accepting the true crossing tends to β − α.
The interval [α,β] may include either endpoint of the unit interval. -/
theorem mesh_time_upper_coverage (hdim : 4*M.b ≤ (d:ℝ))
    (h : TendstoInDistribution (meshTimeUpper M δ t) atTop id (runLaw M.toSamplerData) unitDraw)
    (hα : 0 ≤ α) (hab : α ≤ β) (hβ : β ≤ 1) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real
      {ω | meshTimeUpper M δ t n ω ∈ Icc α β}) atTop (𝓝 (β - α)) :=
  unit_draw_coverage (measurable_meshTimeUpper M hdim δ t) h hα hab hβ

end ParticleReview.Shrinking
