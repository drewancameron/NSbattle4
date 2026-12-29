module

public import ParticleRawSourceInput
public import ParticleRawLiveGaussian
public import ParticleRawGaussianRegularity
import ParticleRawBackward
import MassRegularity

/-! # One continuous raw Gaussian law for all joint coordinates

Use the enlarged list of records and cuts once. First adjoin the live
coordinates by the anchored continuous projection, then read the physical
masses, clocks and completed evidence from that same path. The covariance
kernel and finite contrast laws do not depend on which sampler is selected.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview

variable {d m l : ℕ} {H κ : ℝ} (M : Model d) (F : Tests M m l)

/-- The source for the path approximations also supplies covariance
regularity and both Gaussian clauses for its twice-projected law. -/
theorem rawSource_law (hκ : 0 < κ) (hH : 0 ≤ H)
    (Q : ProbabilityMeasure (LimitPaths H (Fin ((m+1)+l))))
    (hQ : RawPhysicalEvaluations M κ (rawSourceTests M F) Q)
    {A : AdaptiveRule M} (hA : A.RawPhysicalPathCLT κ (rawSourceTests M F) Q) :
    let R := Q.map (recordCutLiveProjectionPath M (evidenceTests M F) hH (Fin.natAdd (m+1)))
    RawCovarianceRegular M κ F H ∧
      RawGaussianLaw M κ F H (R.map (fullObservationProjection M F hH)) := by
  intro R
  obtain ⟨h₂, hc, hg, h₀⟩ := rawSource_input M F hH Q hQ hA
  obtain ⟨hr, hrC, hrG⟩ := raw_live_gaussian M κ (evidenceTests M F) hH (fullSourceList m l)
    (Fin.natAdd (m+1)) (fun j => finSumFinEquiv_symm_apply_natAdd j) Q h₂ hc hg h₀
  exact ⟨rawCovarianceRegular_of_source M κ F hH R hrC hr hκ,
    rawGaussianLaw_fullObservationProjection_of_centered M κ F hH R hrC hrG hr⟩

/-- Keep the common source law available to both algorithms, with their
physical convergence and moment inputs for the later path comparison. -/
theorem exists_rawSource_law (hκ : 0 < κ) (hH : 0 ≤ H) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin ((m+1)+l))),
      let R := Q.map (recordCutLiveProjectionPath M (evidenceTests M F) hH (Fin.natAdd (m+1)))
      RawPhysicalEvaluations M κ (rawSourceTests M F) Q ∧
      RawCovarianceRegular M κ F H ∧
      RawGaussianLaw M κ F H (R.map (fullObservationProjection M F hH)) ∧
      ∀ A : AdaptiveRule M, A = rawRule M κ ∨ A = rawOracleRule M κ →
        A.RawPhysicalPathCLT κ (rawSourceTests M F) Q := by
  obtain ⟨Q, hQ, hA⟩ := commonRawGaussianPhysicalPathLaw_with_moments M hκ hH (rawSourceTests M F)
  obtain ⟨hC, hG⟩ := rawSource_law M F hκ hH Q hQ (hA _ (.inl rfl))
  exact ⟨Q, hQ, hC, hG, hA⟩

/-- The full regularity and Gaussian law clauses on the original tests,
including the singleton clock and singular finite contrasts. -/
theorem rawGaussianLaw_of_model (hκ : 0 < κ) (hH : 0 ≤ H) :
    massRegular M ∧ RawBackwardRegular M κ H ∧ RawCovarianceRegular M κ F H ∧
      ∃ ν : ProbabilityMeasure (LimitPaths H (Coord m l)), RawGaussianLaw M κ F H ν := by
  obtain ⟨_, _, hc, hg, _⟩ := exists_rawSource_law M F hκ hH
  exact ⟨massRegular_of_model M, rawBackwardRegular M hκ H, hc, _, hg⟩

end ParticleReview
