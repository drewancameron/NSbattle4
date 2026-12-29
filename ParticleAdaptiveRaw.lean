module

public import ParticleAdaptiveRawCutoffs
public import ParticleAdaptiveRawRecord
public import ParticleAdaptiveRawPath
public import ParticleAdaptiveRawLaw

/-! # Fixed-horizon weak limits for raw survivor covariance tuning

For κ > 0 use the survivor covariance multiplied by κ, with identity
fallback at singularity. The deterministic comparator uses the covariance
of the true constrained prior multiplied by κ. The laws below are shared
by the two samplers, each run on its own cloud. Agreement with high
probability transfers weak convergence without a moment assertion. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter NestedSampling
namespace ParticleReview
variable {d a : ℕ} {M : Model d} {H κ : ℝ}

/-- The joint report weak limit uses the same continuous law as its
auxiliary physical vector. The cap fallback stays in the row statistic. -/
structure AdaptiveRule.ReportWeak (A : AdaptiveRule M) (F : Fin a → AdaptiveReport d H)
    (Q : ProbabilityMeasure (LimitPaths H (Fin a))) : Prop where
  physical : A.PhysicalPathWeak (fun i => (F i).test M) Q
  joint : TendstoInDistribution (fun n ω i => A.reportValue (F i) n ω) atTop
    (AdaptiveReport.evaluation F) (runLaw M.toSamplerData) Q.toMeasure

/-- The continuous historical records themselves, with the fluid centre
evaluated at each time, converge uniformly in law. -/
theorem commonRawGaussianRecordPathLaw (M : Model d) (hκ : 0 < κ) (hH : 0 ≤ H)
    (f : Fin a → Point d → ℝ) (hf : ∀ i, Measurable (f i))
    (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      (∀ (p : ℕ) (t : Fin p → ClockInterval H) (i : Fin p → Fin a),
        (Q.map (pathEvaluation t i)).toMeasure = multivariateGaussian 0
          (fun u v => rawXiCov M κ (t u) (f (i u)) (t v) (f (i v)))) ∧
      ∀ A : AdaptiveRule M, A = rawRule M κ ∨ A = rawOracleRule M κ →
        TendstoInDistribution (fun n ω => ContinuousMap.pi (fun i =>
          A.fixedRecordPath n hH (hf i) (bf i) ω)) atTop id (runLaw M.toSamplerData) Q.toMeasure := by
  obtain ⟨c,C,h⟩ := rawBand_exists M hκ H
  obtain ⟨Q,hc,ho,he⟩ := commonGaussianRecordPathLaw M h.pos h.lt.le κ hH f hf bf
  refine ⟨Q,?_,?_⟩
  · intro p t i
    rw [he]
    exact congrArg (multivariateGaussian 0) (funext fun u => funext fun v =>
      h.oracleXiCov_eq (t u).2 (t v).2 _ _)
  intro A hA
  obtain ⟨S,hS,hagree⟩ := h.reference hH hA
  exact A.fixedRecordPath_of_agreement hH f hf bf (X := S) (Q := Q)
    (by rcases hS with rfl|rfl; exact hc; exact ho)
    (measurableSet_clipActivation M c C κ H) (h.activation_tendsto hH)
    (fun n ω ha => (hagree n ω ha).recordAt)

/-- Joint records, moving strict cuts, current and revealed masses and log
clocks, in vector J₁ and with the polygon in the uniform topology. -/
theorem commonRawGaussianPhysicalPathLaw (M : Model d) (hκ : 0 < κ) (hH : 0 ≤ H)
    (F : Fin a → PhysicalTest d) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      RawPhysicalEvaluations M κ F Q ∧
      ∀ A : AdaptiveRule M, A = rawRule M κ ∨ A = rawOracleRule M κ →
        A.PhysicalPathWeak F Q := by
  obtain ⟨c,C,h⟩ := rawBand_exists M hκ H
  obtain ⟨Q,hL,both⟩ := commonGaussianPhysicalPathLaw_with_moments M h.pos h.lt.le κ hH F
  refine ⟨Q,h.physicalEvaluations hL,?_⟩
  intro A hA
  obtain ⟨S,hS,hagree⟩ := h.reference hH hA
  exact A.physicalPathWeak_of_agreement hH (both S hS) (measurableSet_clipActivation M c C κ H)
    (h.activation_tendsto hH) (fun n ω ha => (hagree n ω ha).physicalValue F)

/-- Joint convergence at any fixed finite list of physical observations
and capped strict levels. The covariance uses the unclipped deterministic
curve, including the initialization term. -/
theorem commonRawGaussianReportLaw (M : Model d) (hκ : 0 < κ) (hH : 0 ≤ H)
    (F : Fin a → AdaptiveReport d H) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      RawReportLaw M κ F Q ∧
      ∀ A : AdaptiveRule M, A = rawRule M κ ∨ A = rawOracleRule M κ →
        A.ReportWeak F Q := by
  obtain ⟨c,C,h⟩ := rawBand_exists M hκ H
  obtain ⟨Q,hL,both⟩ := commonGaussianReportLaw_with_moments M h.pos h.lt.le κ hH F
  refine ⟨Q,h.reportLaw hL,?_⟩
  intro A hA
  obtain ⟨S,hS,hagree⟩ := h.reference hH hA
  have hm := measurableSet_clipActivation M c C κ H
  have ht := h.activation_tendsto hH
  refine ⟨A.physicalPathWeak_of_agreement hH (both S hS).physical hm ht
    (fun n ω ha => (hagree n ω ha).physicalValue _),?_⟩
  exact tendstoInDistribution_of_agreement (both S hS).joint
    (fun n => Measurable.of_eval fun i => A.measurable_reportValue (F i) n) hm ht
    (fun n => ae_of_all _ fun ω ha => funext fun i => (hagree n ω ha).reportValue (F i))

end ParticleReview
