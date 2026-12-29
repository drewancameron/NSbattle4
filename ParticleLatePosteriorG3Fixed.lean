module

public import ParticleLateFixedRatio
public import ParticleLatePosteriorG3

/-! # Actual variance and the G3 posterior contrast at fixed tolerance

The reported fit divided by population estimates the actual variance
of the stopped posterior contrast relatively for every contrast that
is nonconstant under the prior.
-/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
open scoped BoundedContinuousFunction
namespace ParticleReview.Shrinking
variable {d p : ℕ} (M : Model d) (F : Fin p → Point d →ᵇ ℝ) (c : Fin p → ℝ) {δ t : ℝ}

theorem g3Posterior_fixed
    (hn : ¬ ∃ a : ℝ, (fun x => ∑ i, c i * F i x) =ᵐ[M.prior] fun _ => a)
    (hδ : 0 < δ) (ht : 0 < t) (heq : remainderCentre M t = δ * deadCentre M t) :
    G3PosteriorInference M F c (fun n ω => stopIndex M.toSamplerData n ω δ)
      (posteriorContrastVariance c (posteriorCov M F t)) := by
  have hf := continuousContrast_bb F c
  obtain ⟨hb,hc⟩ := fixed_posterior_moments M hf.meas hf.bound.choose_spec hδ ht heq
  simp only [gridPosterior_contrast,posteriorMean_contrast,gridPosteriorVariance_contrast,
    posteriorInfluence_variance_contrast M F c ht.le] at hb hc
  exact ⟨posteriorContrastVariance_pos M F c ht.le hn,hb,hc,
    g3ReportedPosterior_nonconstant_standardNormal M F hδ c hn⟩

end ParticleReview.Shrinking
