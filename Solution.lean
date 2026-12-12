module

public import FullObservationGaussian
public import FullObservationPathLimit
public import FullObservationApproximation

/-! # The joint central limit theorem for the physical nested sampler -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace NestedSampling
variable {d m l : ℕ}

/-- The complete challenge on every nonnegative deterministic horizon. All
observations use one Gaussian path law under the original finite-sampler rows. -/
theorem generalJointCLT (M : Model d) (F : Tests M m l) (H : ℝ) (hH : 0 ≤ H) :
    PositiveCutoffs M ∧ massRegular M ∧ backwardRegular M H ∧ covarianceRegular M F H ∧
    (∃ ν : ProbabilityMeasure (LimitPaths H (Coord m l)),
      GaussianPathLaw M F H ν ∧
      J1Weak H (runLaw M.toSamplerData) ν.toMeasure (fluctuation M F) pathValue ∧
      UniformWeak H (runLaw M.toSamplerData) ν.toMeasure
        (fun n ω => polygon H (n+2) (fluctuation M F n ω)) pathValue ∧
      PathMoments M F H (fluctuation M F) ν ∧
      PathMoments M F H (fun n ω => polygon H (n+2) (fluctuation M F n ω)) ν ∧
      J1Weak H (runLaw M.toSamplerData) ν.toMeasure (withEvidence M F) (withEvidenceLimit M F)) ∧
    ObservationMoments M F H ∧ CompanionEstimates M F H ∧ StoppedEvidenceCLT M F H := by
  obtain ⟨Q,hQ⟩ := exists_fullSourceLaw M F hH
  obtain ⟨E,hmE,hiE,htE,hclose⟩ := fullObservationApprox_raw_error M F hH
  exact jointCLT_of_fullObservation_approximation M F hH (Q.map (fullObservationProjection M F hH))
    (gaussianPathLaw_fullObservationProjection M F hH Q hQ.covariance hQ.gaussian hQ.squareIntegrable)
    (fullObservationApprox M F hH) (fullObservationApprox_converges M F hH Q hQ)
    (measurable_fullObservationApprox M F hH) E hmE hiE htE hclose

end NestedSampling
