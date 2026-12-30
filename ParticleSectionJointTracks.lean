module

public import ParticleSectionPool
public import ParticleSectionJointWeak

/-! # Weak limits of history statistics under growing shared pools

Agreement through a strict hit controls the inverse image of every
measurable set under the statistic. The same row bound applies when
the statistic combines several reports or depends on a finite deadline.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Topology
namespace ParticleReview.Shared.Draws
open Pool Location

variable {X W U V : Type} [MeasurableSpace X] [MeasurableSpace W]
    [MeasurableSpace U] [MeasurableSpace V]
    {D : Kernel X W} {Q : Kernel W X}
    {ρ : Measure U} [IsProbabilityMeasure ρ] {ν : Measure V} [IsProbabilityMeasure ν]
    {π : Measure X} [IsProbabilityMeasure π] {z L : X → ℝ}
    {δ : ℝ} {moments : Bool} {m : ℕ → ℕ} {S : Draws D Q z ρ ν}

attribute [local irreducible] Pool.pickIndex Pool.pick

/-- A measurable statistic determined by the history through the first
strict hit has the same weak limit under either implementation. -/
theorem Tracks.distribution {E : Type} [NormedAddCommGroup E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {γ : Measure E} [IsProbabilityMeasure γ]
    (ht : S.Tracks moments π m L δ) (T : ∀ n, History X n → E)
    (hm : ∀ n, Measurable (T n))
    (hh : ∀ n (P Q : History X n) i, 1 ≤ i → History.gap z L δ n i P < 0 →
      Slice.Through P Q i → T n P = T n Q)
    (he : TendstoInDistribution (Ω := Pool.DirectNoise X (U × ℝ))
      (m := fun _ => Prod.instMeasurableSpace)
      (fun n ζ => T n (directHistory z (exactDraw S.d S.G) n ζ))
      atTop id (directLaw π (ρ.prod unitDraw)) γ) :
    TendstoInDistribution (Ω := fun n => Pool.DirectNoise X (U × Pool.Block V (m n)) n)
      (m := fun _ => Prod.instMeasurableSpace)
      (fun n ζ => T n (directHistory z (auxiliary (m n) z S.d S.g) n ζ))
      atTop id (fun n => directLaw π (ρ.prod (blockLaw ν (m n))) n) γ := by
  obtain ⟨b,hb,h⟩ := ht
  refine Growing.joint_weak_transfer he
    (fun n => (hm n).comp (Pool.measurable_directHistory S.rank
      (measurable_exactDraw S.md S.mG) n))
    (fun n => (hm n).comp (Pool.measurable_directHistory S.rank
      (measurable_auxiliary (m n) S.rank S.md S.mg) n)) hb ?_
  intro n A hA
  have hd := h n (T n ⁻¹' A) (hm n hA) (fun P Q i hi hg hPQ =>
    iff_of_eq (congrArg (· ∈ A) (hh n P Q i hi hg hPQ)))
  refine hd.trans (le_mul_of_one_le_left ((abs_nonneg _).trans hd) ?_)
  cases moments <;> simp [population]
  linarith

end ParticleReview.Shared.Draws
