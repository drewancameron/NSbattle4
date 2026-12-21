module

public import RefreshRegularity
public import RefreshBalance
public import RefreshEnvelope
public import RefreshCutoff
public import RefreshGaussian
public import RefreshGaussianBalance
public import RefreshPrediction
public import RefreshBirthKernel
public import RefreshPriorRedraw
public import RefreshApplications
public import RefreshGaussianCLT
public import RefreshGaussianSource
public import RefreshOrbitSpan
public import RefreshSourceBound
public import RefreshDrivingCLT
public import RefreshLiveTrim
public import RefreshTraceIntegral
public import RefreshRecordPathCLT
public import RefreshRecordCutMoments
public import RankKernels
public import RankRecordMoments
public import RankHeavyTail
public import HistoricalEndpoint
public import HistoricalBinBound
public import RecordPriorPositivity
public import DirectBirthBracket
public import BorelRecordPathCLT

/-! # Ordered refreshment schedules and measurable likelihood ranks

A prior-invariant schedule has all positive integer mixed-word source moments.
For reversible factors the joint record and moving-cut path theorem includes
both moment packages. A measurable rank presentation transfers the bounded
record path theorem to the target sampler and its own product law. The full observation
claim `RefreshSchedule.JointCLTConclusion` is proved for the Gaussian schedule. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace NestedSampling

/-- G2T.59 for any one fixed bounded Borel test, including both endpoints. -/
theorem recordComparisonError_tendsto_of_borel {d : ℕ} (M : Model d) {H t : ℝ}
    (ht : t ∈ Icc 0 H) {f : Point d → ℝ} (hf : Measurable f) {B : ℝ}
    (hb : ∀ x, |f x| ≤ B) :
    Tendsto (fun n => lpNorm (fun ω => recordComparisonError M n ω t f) 2 (runLaw M.toSamplerData n))
      atTop (𝓝 0) :=
  recordComparisonError_tendsto_of_residualLimits M ht hf hb (recordResidualLimits_of_borel M ht hf hb)

end NestedSampling
