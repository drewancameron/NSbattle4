module

public import ParticleLatePosteriorLinear
public import ParticleLateJoint

/-! # Posterior contrast inference for different terminal events

The observations can have different stopping indices. The fitted
variance uses one common late prefix for the combined observable.
At positive variance it is relatively consistent for the actual
variance of the contrast with its original, possibly different, indices.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling NestedSampling.EvidenceBounds
namespace ParticleReview.Shrinking
variable {d p : ℕ} {M : Model d} {F : Fin p → Point d → ℝ}
  {X : ∀ n, Noise M.toSamplerData n → Fin p → ℝ}
  {J : EventRule M}

/-- The scalar statistic and its G3 fit need not use the same index. -/
structure PosteriorContrastLimits (M : Model d) (Y : ∀ n, Noise M.toSamplerData n → ℝ)
    (m : ℝ) (U : ∀ n, Noise M.toSamplerData n → ℝ) (V : ℝ) : Prop where
  nonneg : 0 ≤ V
  clt : TendstoInDistribution (fun n ω => Real.sqrt (population n) * (Y n ω - m))
    atTop id (runLaw M.toSamplerData) (gaussianReal 0 V.toNNReal)
  variance : Tendsto (fun n => population n * ProbabilityTheory.variance (Y n)
    (runLaw M.toSamplerData n)) atTop (𝓝 V)
  fit : PosteriorConsistent M U V
  ratio : 0 < V → ∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n {ω |
    ε ≤ |(U n ω / population n) /
      ProbabilityTheory.variance (Y n) (runLaw M.toSamplerData n) - 1|}) atTop (𝓝 0)
  pivot : 0 < V → TendstoInDistribution (fun n ω =>
    (Y n ω - m) / (Real.sqrt (U n ω) / Real.sqrt (population n)))
    atTop id (runLaw M.toSamplerData) (gaussianReal 0 1)

private theorem posteriorContrast_limits {Y U : ∀ n, Noise M.toSamplerData n → ℝ}
    {g : Point d → ℝ} {m V : ℝ}
    (h : LateMarkLimits (.gaussian M) g (fun n ω => Y n ω - m) J V)
    (hg : ∫ x, g x ∂M.prior = 0) (hm : ∀ n, Measurable (Y n))
    (hu : PosteriorConsistent M U V) :
    PosteriorContrastLimits M Y m U V := by
  have hw := h.clt
  simp only [hg,sub_zero] at hw
  have hv := h.variance.congr fun n => by
    rw [variance_sub_const (hm n).aestronglyMeasurable]
  refine ⟨h.nonneg,hw,hv,hu,?_,?_⟩
  · intro hp ε hε
    simpa only [div_div] using varianceRatio_of_common_limit (runLaw M.toSamplerData)
      U _ hp hv hu.tends ε hε
  · intro hp
    simpa only [div_div_eq_mul_div,mul_comm (Real.sqrt _)] using
      studentized_gaussian_rows hp hw hu.meas hu.tends

/-- The target matrix is the covariance of the limiting influence marks.
The fit can be formed as the mean squared score of the combined mark by
`gridPosteriorVariance_sum`. -/
theorem latePosteriorContrast (hf : ∀ i, BB (F i))
    (hx : ∀ i, LateApprox (.gaussian M) (posteriorInfluence M (F i))
      (fun n ω => X n ω i - posteriorMean M (F i)))
    (c : Fin p → ℝ) (hm : ∀ n, Measurable (J n))
    (hl : ∀ l : ℕ, ∀ᶠ n in atTop, ∀ ω, completed n l ≤ J n ω) :
    let K := lateMatrix (.gaussian M) (fun i => posteriorInfluence M (F i))
    PosteriorContrastLimits M (fun n ω => ∑ i, c i * X n ω i)
      (∑ i, c i * posteriorMean M (F i))
      (fun n ω => (∑ b, (∑ i, c i * gridPosteriorScore M (F i) n ω (J n ω) b)^2) / population n)
      (∑ i, ∑ j, c i * c j * K i j) := by
  intro K
  have hg (i) := posteriorInfluence_bb M (hf i).meas (hf i).bound.choose_spec
  have h := lateContrast (V := fun n ω i => X n ω i - posteriorMean M (F i))
    (RefreshSchedule.gaussian_reversible M) hg hx c hm hl
  simp only [mul_sub,Finset.sum_sub_distrib,← posteriorInfluence_sum M hf c] at h
  have hc := posteriorContrast_bb hf c
  obtain ⟨_,hw⟩ := gaussian_late_posterior M hc.meas hc.bound.choose_spec hm hl
  refine posteriorContrast_limits h (posteriorInfluence_integral M hc.meas hc.bound.choose_spec) ?_ ?_
  · intro n
    apply Finset.measurable_fun_sum
    intro i _
    apply Measurable.const_mul
    simpa only [sub_add_cancel] using ((hx i).1 n).add_const (posteriorMean M (F i))
  · have hu := hw.fit
    rw [tendsto_nhds_unique hw.mark.limit h.limit] at hu
    simpa only [gridPosteriorVariance_sum] using hu

end ParticleReview.Shrinking
