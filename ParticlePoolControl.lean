module

public import ParticlePoolUniform
public import ParticlePoolLocal
public import ParticlePoolEnvelope

/-! # The same integrated strip bound at all pool sizes

The integral uses the unnormalised prior on the smaller strict cut.
The estimate is uniform in the number of new candidates and needs
no lower bound on the mass of a nonempty section. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Pool

variable {X W : Type} [MeasurableSpace X] [MeasurableSpace W]
    {π : Measure X} {ν : Measure W} [IsProbabilityMeasure π] [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z f : X → ℝ} {a b B : ℝ}

theorem step_variation (m : ℕ) (h : (π ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q)
    (hz : Measurable z) (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) (hab : a ≤ b) :
    (∫ x in {x | z x < a}, |step D Q m z b f x - step D Q m z a f x| ∂π) ≤
      2 * B * ∫ y, strip z a b y ∂π :=
  averaged_variation h hz (fun c t => op (Q t.2) m z c f t.1)
    (fun _ => (measurable_conditional Q m hz hf hb).comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
    (fun c t => abs_op_le _ m z c hb t.1) (fun w => op_variation (Q w) m hz hf hb hab)

theorem common_variation (h : (π ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q)
    (hz : Measurable z) (hu : π.map z = unitDraw)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) (hab : a ≤ b) :
    (∫ x in {x | z x < a}, |sectionStep D Q z b f x - sectionStep D Q z a f x| ∂π) ≤
      2 * B * (b-a) ∧
    ∀ m, (∫ x in {x | z x < a}, |step D Q m z b f x - step D Q m z a f x| ∂π) ≤
      2 * B * (b-a) := by
  obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure π
  have hB := (abs_nonneg _).trans (hb x)
  have e := mul_le_mul_of_nonneg_left (strip_uniform hz hu hab) (show 0 ≤ 2*B by positivity)
  exact ⟨(sectionStep_variation h hz hf hb hab).trans e,
    fun m => (step_variation m h hz hf hb hab).trans e⟩

end ParticleReview.Pool
