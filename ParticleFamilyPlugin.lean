module

public import ParticleFamilyEstimate
public import ParticleFamilyUniform

/-! # G1. Uniform consistency of the fitted covariance from the seed forest -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d m : ℕ} {M : Model d} (S : RefreshSchedule M)
    {H C D : ℝ} {f g : Point d → ℝ}

theorem continuousOn_cutCovariance (h : MarkedGramLLN S) (H : ℝ) {u : ℝ} (hu : u ∈ Icc 0 H)
    (hf : Measurable f) (hg : Measurable g) (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D) :
    ContinuousOn (fun t => cutCovariance S t f u g) (Icc 0 H) :=
  continuousOn_cutCovariance_of_target S hf bf (continuousOn_markedGramTarget S h H hu hf hg bf bg)

theorem familyCovarianceFit_uniform (hrev : S.Reversible) (h : MarkedGramLLN S) (hH : 0 ≤ H)
    (hf : Measurable f) (hg : Measurable g) (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D) :
    UniformPairL2 M H (fun n ω t u => familyCovarianceFit S n ω t f u g - cutCovariance S t f u g) :=
  familyCovarianceFit_transfer S hrev hH hf hg bf bg (markedGram_uniform S h hH hf hg bf bg)
    (fun _ hu => continuousOn_cutCovariance S h H hu hf hg bf bg)
    (fun _ hu => continuousOn_cutCovariance S h H hu hg hf bg bf)

/-- The maximum over the prescribed pairs of marks and the supremum over
both times precede integration. This includes the empty list. -/
theorem genealogicalCovariance_of_markedGramLLN (hrev : S.Reversible) (h : MarkedGramLLN S)
    (hH : 0 ≤ H) (F : Fin m → Point d → ℝ) (hf : ∀ i, Measurable (F i))
    (bf : ∀ i, ∃ B : ℝ, ∀ x, |F i x| ≤ B) :
    GenealogicalCovariance S H F := by
  constructor
  · exact UniformPairL2.finite_max fun ij : Fin m × Fin m =>
      markedGram_uniform S h hH (hf ij.1) (hf ij.2) (bf ij.1).choose_spec (bf ij.2).choose_spec
  · exact UniformPairL2.finite_max fun ij : Fin m × Fin m =>
      familyCovarianceFit_uniform S hrev h hH (hf ij.1) (hf ij.2)
        (bf ij.1).choose_spec (bf ij.2).choose_spec

end ParticleReview
