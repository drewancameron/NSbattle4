module

public import ParticleAdaptiveMarkedRatio
public import ParticleAdaptiveMarkedLaw
public import ParticleAdaptivePayoffLLN

/-! # Adaptive posterior CLT for bounded Borel observables

The two raw rules share the Gaussian source for the posterior contrast.
The denominator uses the same positive payoff on the same row. Its
consistency suffices even when the index depends on the full row. -/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace ParticleReview

variable {d : ℕ} (M : Model d) (g : PositivePayoff d) {κ H t δ B : ℝ} {f : Point d → ℝ}

/-- One contrast source identifies the variance for both rules and
every consistent index with limiting clock value in [0,H). -/
theorem adaptiveBorelPosteriorLaw (hκ : 0 < κ) (hH : 0 ≤ H)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) :
    let hm := g.measurable_posteriorMark M hf
    let bm := g.posteriorMark_bound M hb
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin 3)),
      RawPhysicalEvaluations M κ (borelTotalSource hm bm) Q ∧
      ∀ A : AdaptiveRule M, A = rawRule M κ ∨ A = rawOracleRule M κ →
      ∀ {t : ℝ} (ht : t ∈ Ico 0 H) (K : ∀ n, Noise M.toSamplerData n → ℕ),
      (∀ n, Measurable (K n)) →
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n
        {ω | ε ≤ |(K n ω : ℝ) / population n - t|}) atTop (𝓝 0)) →
      TendstoInDistribution (fun n ω => Real.sqrt (population n) *
        (A.markedPosterior g f n ω (K n ω) - g.posteriorMean M f))
        atTop id (runLaw M.toSamplerData)
        (gaussianReal 0 (variance (borelTotalAt M hH hm bm ⟨t,ht.1,ht.2.le⟩)
          Q.toMeasure / (g.mean M) ^ 2).toNNReal) := by
  intro hm bm
  obtain ⟨Q, hQ, contrast⟩ := adaptiveBorelTotalLaw M hκ hH hm bm
  obtain ⟨_, _, denominator⟩ := adaptiveBorelTotalLaw M hκ hH g.measurable g.bounded
  refine ⟨Q, hQ, ?_⟩
  intro A hA t ht K hK hc
  exact A.markedPosterior_clt g hf hb K hK (contrast A hA ht K hK hc)
    (denominator A hA ht K hK hc)

/-- The common scalar variance is independent of the choice of
measurable index with the specified limiting clock value. -/
theorem adaptiveBorelPosteriorCLT (hκ : 0 < κ) (ht : 0 ≤ t)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ A : AdaptiveRule M, A = rawRule M κ ∨ A = rawOracleRule M κ →
      ∀ K : ∀ n, Noise M.toSamplerData n → ℕ, (∀ n, Measurable (K n)) →
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n
        {ω | ε ≤ |(K n ω : ℝ) / population n - t|}) atTop (𝓝 0)) →
      TendstoInDistribution (fun n ω => Real.sqrt (population n) *
        (A.markedPosterior g f n ω (K n ω) - g.posteriorMean M f))
        atTop id (runLaw M.toSamplerData) (gaussianReal 0 V.toNNReal) := by
  have hu : t ∈ Ico 0 (t + 1) := ⟨ht, lt_add_one t⟩
  obtain ⟨Q, _, both⟩ := adaptiveBorelPosteriorLaw M g hκ (ht.trans hu.2.le) hf hb
  exact ⟨_, div_nonneg (variance_nonneg _ _) (sq_nonneg _), fun A hA => both A hA hu⟩

/-- First strict post-replacement hit for the positive payoff, with
the exact completed numerator and denominator at this uncapped hit. -/
theorem adaptiveBorelStoppedPosteriorCLT (hκ : 0 < κ) (hδ : 0 < δ)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ A : AdaptiveRule M, A = rawRule M κ ∨ A = rawOracleRule M κ →
      TendstoInDistribution (fun n ω => Real.sqrt (population n) *
        (A.markedPosterior g f n ω (g.adaptiveIndex A hδ n ω) - g.posteriorMean M f))
        atTop id (runLaw M.toSamplerData) (gaussianReal 0 V.toNNReal) := by
  obtain ⟨t, ht, heq, _⟩ := g.crossing M hδ
  obtain ⟨V, hV, both⟩ := adaptiveBorelPosteriorCLT M g hκ ht.le hf hb
  exact ⟨V, hV, fun A hA => both A hA (g.adaptiveIndex A hδ) (g.measurable_adaptiveIndex A hδ)
    (g.adaptiveIndex_lln hκ hA hδ ht heq)⟩

end ParticleReview
