module

public import ParticleSectionJointTracks
public import ParticleSectionResponseReports

/-! # Marginal Gaussian laws for stopped shared pools

The distribution comparison is applied to the centred and scaled
history statistic. Each implementation uses its own event space,
with a common centre and variance for each report. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Topology
namespace ParticleReview.Shared.Draws
open Pool Location

variable {X W U V : Type} [MeasurableSpace X] [MeasurableSpace W]
    [MeasurableSpace U] [MeasurableSpace V]
    {D : Kernel X W} {Q : Kernel W X}
    {ρ : Measure U} [IsProbabilityMeasure ρ] {ν : Measure V} [IsProbabilityMeasure ν]
    {π : Measure X} [IsProbabilityMeasure π] {z L u : X → ℝ}
    {δ t : ℝ} {moments : Bool} {m : ℕ → ℕ} {S : Draws D Q z ρ ν}

attribute [local irreducible] Pool.pickIndex Pool.pick

private theorem Tracks.marginal (ht : S.Tracks moments π m L δ)
    (T : ∀ n, History X n → ℝ) (hm : ∀ n, Measurable (T n))
    (hh : ∀ n (P Q : History X n) i, 1 ≤ i → History.gap z L δ n i P < 0 →
      Slice.Through P Q i → T n P = T n Q)
    {c v : ℝ}
    (he : Growing.SectionGaussian π (ρ.prod unitDraw)
      (fun n ζ => Real.sqrt (population n) *
        (T n (directHistory z (exactDraw S.d S.G) n ζ) - c)) v) :
    Growing.WeakReport (Ω := fun n => Pool.DirectNoise X (U × Pool.Block V (m n)) n)
      (fun n => directLaw π (ρ.prod (blockLaw ν (m n))) n)
      (fun n ζ => T n (directHistory z (auxiliary (m n) z S.d S.g) n ζ)) c v := by
  refine ⟨fun n => (hm n).comp (Pool.measurable_directHistory S.rank
    (measurable_auxiliary (m n) S.rank S.md S.mg) n), ?_⟩
  exact ht.distribution (fun n P => Real.sqrt (population n) * (T n P - c))
    (fun n => ((hm n).sub_const c).const_mul _) (fun n P Q i hi hg hPQ => by
      rw [hh n P Q i hi hg hPQ]) he

variable [IsMarkovKernel D] [IsMarkovKernel Q]

/-- Both strict searches on the growing pool inherit the exact sampler's
marginal laws for a bounded total and a bounded posterior observable. -/
theorem Tracks.gaussian {η : Measure W} [IsProbabilityMeasure η]
    (ht : S.Tracks moments π m L δ)
    (run : Growing.SectionRun π (ρ.prod unitDraw) η D Q z (exactDraw S.d S.G))
    (stop : Growing.SectionStop π (ρ.prod unitDraw) z (exactDraw S.d S.G) L δ t)
    (hu : Measurable u) (bu : ∃ U : ℝ, ∀ x, |u x| ≤ U) :
    Growing.WeakReports π (fun n => ρ.prod (blockLaw ν (m n))) z
      (fun n => auxiliary (m n) z S.d S.g) L u δ t (∫ x, u x ∂π)
      (Growing.sectionPosteriorMean π L u) (Growing.sectionResponseVariance π D Q z u t)
      (Growing.sectionPosteriorVariance π D Q z L u t) := by
  let F := exactDraw S.d S.G
  let R (n : ℕ) := directHistory z F n
  let P (n : ℕ) := directHistory z (auxiliary (m n) z S.d S.g) n
  let law (n : ℕ) := directLaw π (ρ.prod (blockLaw ν (m n))) n
  let α := ∫ x, u x ∂π
  let β := Growing.sectionPosteriorMean π L u
  let A := Growing.sectionResponseVariance π D Q z u t
  let B := Growing.sectionPosteriorVariance π D Q z L u t
  have key (J : ∀ n, History X n → ℕ) (hj : ∀ n, Measurable (J n))
      (hh : ∀ n (P Q : History X n) i, 1 ≤ i → History.gap z L δ n i P < 0 →
        Slice.Through P Q i → J n P = J n Q ∧ J n P ≤ i)
      (ha : Growing.SectionGaussian π (ρ.prod unitDraw)
        (fun n ζ => Growing.sectionReport π z F u (J n (R n ζ)) ζ) A)
      (hb : Growing.SectionGaussian π (ρ.prod unitDraw)
        (fun n ζ => Growing.sectionPosteriorReport π z F L u (J n (R n ζ)) ζ) B) :
      Growing.WeakReport law (fun n ζ => History.total z u n (J n (P n ζ)) (P n ζ)) α A ∧
      Growing.WeakReport law (fun n ζ => History.posterior z L u n (J n (P n ζ)) (P n ζ)) β B := by
    constructor
    · refine ht.marginal (fun n H => History.total z u n (J n H) H)
        (fun n => History.measurable_total_index S.rank hu (hj n)) ?_ ha
      intro n P Q i hi hg hPQ
      obtain ⟨he,hle⟩ := hh n P Q i hi hg hPQ
      rw [← he, (hPQ.mono hle).total]
    · refine ht.marginal (fun n H => History.posterior z L u n (J n H) H)
        (fun n => History.measurable_posterior_index S.rank stop.score hu (hj n)) ?_ hb
      intro n P Q i hi hg hPQ
      obtain ⟨he,hle⟩ := hh n P Q i hi hg hPQ
      rw [← he, (hPQ.mono hle).posterior]
  obtain ⟨ha,ha'⟩ := stop.gaussian_total run hu bu
  obtain ⟨hb,hb'⟩ := stop.gaussian_posterior run hu bu
  exact ⟨key _ (History.measurable_index S.rank stop.score δ)
    (fun _ _ _ _ hi hg hPQ => hPQ.index hi hg) ha hb,
    fun b hc => key _ (fun n => History.measurable_deadline S.rank stop.score δ (b n) n)
      (fun n _ _ _ hi hg hPQ => hPQ.deadline hi hg (b n)) (ha' b hc) (hb' b hc)⟩

end ParticleReview.Shared.Draws
