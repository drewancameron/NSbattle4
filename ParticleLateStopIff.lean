module

public import ParticleLateStopCriterion
public import ParticleLateTimeFailure
public import ParticleLateEdge

/-! # Sharp dimension threshold for the time fluctuation

Both equivalences quantify over all deterministic positive tolerances
tending to zero. The first even allows the centered Gaussian variance
to depend on the sequence and to be zero. The second uses the observed
family standard error on the original row. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real NestedSampling
open scoped Topology NNReal
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

private theorem time_margin (hdim : 4 * M.b ≤ (d : ℝ)) :
    ∃ δ : ℕ → ℝ, (∀ n, 0 < δ n) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ t : ℕ → ℝ, (∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)) →
        ∃ c u : ℝ, 0 < c ∧ 0 < u ∧ ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real {ω |
          sqrt (population n) * (t n - firstHitTime M (δ n) n ω) ≤ u} ≤ 1/2 - c := by
  rcases hdim.eq_or_lt with he|hl
  · obtain ⟨l,h⟩ := shrinking_time_boundary_margin M he.symm
    exact ⟨fun n => r (log (population n) + 4*l),h⟩
  obtain ⟨C,_,hp,hd,h⟩ := shrinking_time_failure M hl
  refine ⟨fun n => r (C * log (population n)),hp,hd,?_⟩
  intro t ht
  exact ⟨1/4,1,by norm_num,zero_lt_one,
    (h t ht 1).eventually_le_const (by norm_num)⟩

/-- A single deterministic sequence defeats both conclusions. The raw
fluctuation excludes even a point mass at zero. -/
theorem shrinking_time_counterexample (hdim : 4 * M.b ≤ (d : ℝ)) :
    ∃ (δ t : ℕ → ℝ) (hδ : ∀ n, 0 < δ n), Tendsto δ atTop (𝓝 0) ∧
      (∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)) ∧
      let D := fun n ω => t n - firstHitTime M (δ n) n ω
      let K := fun n ω => stopIndex M.toSamplerData n ω (δ n)
      (∀ v : ℝ≥0, ¬ TendstoInDistribution (fun n ω => sqrt (population n) * D n ω)
        atTop id (runLaw M.toSamplerData) (gaussianReal 0 v)) ∧
      ∀ v : ℝ≥0, 0 < v → ¬ TendstoInDistribution
        (fun n ω => stoppedTotal M (hδ n) n ω * D n ω / g3EvidenceSE M n (K n ω) ω)
        atTop id (runLaw M.toSamplerData) (gaussianReal 0 v) := by
  obtain ⟨δ,hδ,hd,h⟩ := time_margin M hdim
  obtain ⟨_,t,ht,_⟩ := shrinkingEvidence_all M hδ hd
  obtain ⟨c,u,hc,hu,hm⟩ := h t ht
  refine ⟨δ,t,hδ,hd,ht,?_,fun _ hv => shrinking_time_pivot_failure M hc hu hδ hd hm hv⟩
  intro v
  simpa only [mul_one] using shrinking_time_margin_failure M hc hu zero_lt_one hm v

/-- The deterministic crossing minus the strict physical time has a
centered Gaussian limit on the root-population scale for every shrinking
tolerance precisely below the dimension threshold. -/
theorem shrinking_time_iff :
    (∀ {δ t : ℕ → ℝ}, (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      (∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)) →
      ∃ v : ℝ≥0, TendstoInDistribution
        (fun n ω => sqrt (population n) * (t n - firstHitTime M (δ n) n ω))
        atTop id (runLaw M.toSamplerData) (gaussianReal 0 v)) ↔ (d : ℝ) < 4 * M.b := by
  constructor
  · intro h
    by_contra! hdim
    obtain ⟨δ,t,hδ,hd,ht,hbad,_⟩ := shrinking_time_counterexample M hdim
    obtain ⟨v,hv⟩ := h hδ hd ht
    exact hbad v hv
  · exact fun hdim _ _ hδ hd ht => ⟨_,shrinking_time_raw M hdim hδ hd ht⟩

/-- The same threshold is sharp for the fully observed G3 time pivot. -/
theorem shrinking_time_pivot_iff :
    (∀ {δ t : ℕ → ℝ} (hδ : ∀ n, 0 < δ n), Tendsto δ atTop (𝓝 0) →
      (∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)) →
      let D := fun n ω => t n - firstHitTime M (δ n) n ω
      let K := fun n ω => stopIndex M.toSamplerData n ω (δ n)
      TendstoInDistribution (fun n ω => stoppedTotal M (hδ n) n ω * D n ω /
        g3EvidenceSE M n (K n ω) ω) atTop id (runLaw M.toSamplerData) (gaussianReal 0 1)) ↔
      (d : ℝ) < 4 * M.b := by
  constructor
  · intro h
    by_contra! hdim
    obtain ⟨δ,t,hδ,hd,ht,_,hbad⟩ := shrinking_time_counterexample M hdim
    exact hbad 1 zero_lt_one (h hδ hd ht)
  · exact fun hdim _ _ hδ hd ht => (shrinking_time_subcritical M hdim hδ hd ht).2

end ParticleReview.Shrinking
