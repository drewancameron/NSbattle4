module

public import MassRegularity
public import ObservationScale
public import PositiveCutoffs
public import StoppingPath

/-! # Remaining inputs to the general joint CLT -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace NestedSampling.ProofPlan
variable {d m l : ℕ}

/-- Once the fixed-horizon inputs hold on one Gaussian law, the unconditional
mass and cutoff theorems, moment rescaling and uncapped stopping corollary
supply the other conclusions of the challenge. -/
theorem assemble_of_fixedHorizon (M : Model d) (F : Tests M m l) (H : ℝ) (hH : 0 ≤ H)
    (response : backwardRegular M H) (covariance : covarianceRegular M F H)
    (ν : ProbabilityMeasure (LimitPaths H (Coord m l)))
    (gaussian : GaussianPathLaw M F H ν)
    (raw : J1Weak H (runLaw M.toSamplerData) ν.toMeasure (fluctuation M F) pathValue)
    (poly : UniformWeak H (runLaw M.toSamplerData) ν.toMeasure
      (fun n ω => polygon H (n+2) (fluctuation M F n ω)) pathValue)
    (rawMoments : PathMoments M F H (fluctuation M F) ν)
    (polyMoments : PathMoments M F H (fun n ω => polygon H (n+2) (fluctuation M F n ω)) ν)
    (parts : J1Weak H (runLaw M.toSamplerData) ν.toMeasure (withEvidence M F)
      (withEvidenceLimit M F))
    (companions : CompanionEstimates M F H) : JointCLTConclusion M F H :=
  assemble M F H hH (positiveCutoffs M) (massRegular_of_model M) response covariance
    ν gaussian raw poly rawMoments polyMoments parts (observationMoments_of_pathMoments rawMoments)
    companions (stoppedEvidenceCLT_of_polygon gaussian poly)

end NestedSampling.ProofPlan
