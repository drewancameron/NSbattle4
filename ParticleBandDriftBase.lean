module

public import ParticleMeshBirthSplit
public import ParticleModeratePeakPrefix
import RefreshGaussianRows
import StoppingMeasurability

/-! # Strict-cut predictors on a fixed prefix -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling Real
namespace ParticleReview.Shrinking
variable {d : ℕ}

/-- Predicted strict-cut probability after drawing the deletion order. -/
def bandPrediction (M : Model d) (a : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (i : ℕ) :=
  let S := RefreshSchedule.gaussian M
  survivorRefreshMean M S.moves (S.live n ω i) (ω.2 i).1 (rankMark M a)

/-- Average the strict-cut probability over all live labels with the walk
cutoff fixed at the deterministic remaining weight. -/
def bandFrozen (M : Model d) (a : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (i : ℕ) :=
  (RefreshSchedule.gaussian M).liveMean n ω i
    (replacementTest M (remainingWeight n i) (rankMark M a))

theorem bandPrediction_integrable (M : Model d) (a : ℝ) (n i : ℕ) :
    Integrable (fun ω => bandPrediction M a n ω i) (runLaw M.toSamplerData n) :=
  ((RefreshSchedule.gaussian M).borelBirthLaw n i _ (rankMark_measurable M _)
    ⟨1,rankMark_bound M _⟩).2.2.1

theorem bandFrozen_integrable (M : Model d) (a : ℝ) (n i : ℕ) :
    Integrable (fun ω => bandFrozen M a n ω i) (runLaw M.toSamplerData n) := by
  have h : Measurable (fun ω => bandFrozen M a n ω i) := by
    simp only [bandFrozen,RefreshSchedule.gaussian_liveMean]
    exact measurable_liveMean _ _ _ (measurable_iterate_attemptTest M _ M.T
      (rankMark_measurable M _))
  exact .of_bound h.aestronglyMeasurable 1 (ae_of_all _ fun ω => abs_liveMean
    (.gaussian M) (abs_iterate_attemptTest_le M _ M.T (rankMark_bound M _)) n ω i)

end ParticleReview.Shrinking
