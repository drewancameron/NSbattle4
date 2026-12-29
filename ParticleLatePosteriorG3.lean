module

public import ParticleLatePosteriorBridge
public import ParticleLatePosteriorQuadratic

/-! # Studentization with the original G3 posterior interface

For bounded continuous observables the reported contrast, its fitted
variance and the pivot are the ones used in the finite-time inference
theorems. The relative comparison uses the actual variance of the
reported contrast on the original run.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
open scoped BoundedContinuousFunction
namespace ParticleReview.Shrinking
variable {d p : ℕ} (M : Model d) (F : Fin p → Point d →ᵇ ℝ) (c : Fin p → ℝ)
  {k : EventRule M}

structure G3PosteriorInference (k : EventRule M) (V : ℝ) : Prop where
  positive : 0 < V
  bias : Tendsto (fun n => Real.sqrt (population n) *
    ((∫ ω, ∑ i, c i * completedPosterior M F n ω (k n ω) i ∂runLaw M.toSamplerData n) -
      ∑ i, c i * posteriorExpectation M F i)) atTop (𝓝 0)
  limits : PosteriorContrastLimits M
    (fun n ω => ∑ i, c i * completedPosterior M F n ω (k n ω) i)
    (∑ i, c i * posteriorExpectation M F i)
    (fun n ω => posteriorContrastVariance c (g3PosteriorCov M F n ω (k n ω))) V
  pivot : TendstoInDistribution (fun n ω => g3PosteriorPivot M F c n ω (k n ω))
    atTop id (runLaw M.toSamplerData) (gaussianReal 0 1)

variable {M F c}

theorem G3PosteriorInference.ratio {V : ℝ} (h : G3PosteriorInference M F c k V)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω |
      ε ≤ |(posteriorContrastVariance c (g3PosteriorCov M F n ω (k n ω)) / population n) /
        variance (fun ξ => ∑ i, c i * completedPosterior M F n ξ (k n ξ) i)
          (runLaw M.toSamplerData n) - 1|}) atTop (𝓝 0) :=
  h.limits.ratio h.positive ε hε

variable (M F c)

theorem g3Posterior_late
    (hn : ¬ ∃ a : ℝ, (fun x => ∑ i, c i * F i x) =ᵐ[M.prior] fun _ => a)
    (hm : ∀ n, Measurable (k n))
    (hl : ∀ l : ℕ, ∀ᶠ n in atTop, ∀ ω, completed n l ≤ k n ω) :
    G3PosteriorInference M F c k (lateMarkVariance (.gaussian M)
      (posteriorInfluence M (fun x => ∑ i, c i * F i x))) := by
  have hf := continuousContrast_bb F c
  obtain ⟨h,hb,hv,hr⟩ := gaussian_late_posterior_moments M hf.meas hf.bound.choose_spec hm hl
  have hp := latePosteriorVariance_pos M hf hn h.mark.limit
  have hw := h.pivot hp
  have hc : PosteriorContrastLimits M
      (fun n ω => gridPosterior (.gaussian M) (fun x => ∑ i, c i * F i x) n ω (k n ω))
      (posteriorMean M (fun x => ∑ i, c i * F i x))
      (fun n ω => gridPosteriorVariance M (fun x => ∑ i, c i * F i x) n ω (k n ω))
      (lateMarkVariance (.gaussian M) (posteriorInfluence M (fun x => ∑ i, c i * F i x))) :=
    ⟨hp.le,h.clt,hv,h.fit,hr,h.pivot⟩
  simp only [gridPosterior_contrast,posteriorMean_contrast,gridPosteriorVariance_contrast] at hb hc
  simp only [gridPosteriorPivot_contrast] at hw
  exact ⟨hp,hb,hc,hw⟩

theorem g3Posterior_shrinking
    (hn : ¬ ∃ a : ℝ, (fun x => ∑ i, c i * F i x) =ᵐ[M.prior] fun _ => a)
    {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0)) :
    G3PosteriorInference M F c (fun n ω => stopIndex M.toSamplerData n ω (δ n))
      (lateMarkVariance (.gaussian M) (posteriorInfluence M (fun x => ∑ i, c i * F i x))) :=
  g3Posterior_late M F c hn (fun _ => measurable_stopIndex ..) (gaussian_late_stop M hδ hd)

end ParticleReview.Shrinking
