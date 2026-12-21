module

public import RefreshConclusion
public import RefreshBinBound
public import RefreshRandomWalkBalance
public import RefreshBox
import MassRegularity

/-! # Regularity for reversible schedules and the uniform box walk -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace NestedSampling.RefreshSchedule
variable {d m l : ℕ} {M : Model d} (S : RefreshSchedule M)

theorem invariant_moves (h : S.Reversible) : ∀ R ∈ S.moves, R.Invariant M.prior := by
  intro R hR
  let := S.markov_moves R hR
  exact (S.reversible_moves h R hR).invariant

/-- The first four conjuncts of the path claim, for every prior-invariant list.
Only the cutoff argument needs invariance. -/
theorem regularity (hInv : ∀ R ∈ S.moves, R.Invariant M.prior)
    (F : RefreshTests M S.moves m l) (H : ℝ) :
    S.PositiveCutoffs ∧ massRegular M ∧ refreshBackwardRegular M S.moves H ∧
      refreshCovarianceRegular M S.moves F H :=
  ⟨S.positiveCutoffs hInv, massRegular_of_model M,
    refreshBackwardRegular_of_model M S.moves S.markov_moves H,
    refreshCovarianceRegular_of_model M S.moves S.markov_moves F H⟩

variable (M) {w : Fin d → ℝ}

/-- Exactly M.T attempts, with independent uniform increments on the full box. -/
def boxWalk (hw : ∀ i, 0 < w i) : RefreshSchedule M :=
  letI := boxIncrementLaw_isProbabilityMeasure hw
  randomWalk M (boxIncrementLaw w)

theorem boxWalk_reversible (hw : ∀ i, 0 < w i) : (boxWalk M hw).Reversible := by
  let := boxIncrementLaw_isProbabilityMeasure hw
  exact randomWalk_reversible M (boxIncrementLaw w) (boxIncrementLaw_measurePreserving_neg w)

theorem boxWalk_regularity (hw : ∀ i, 0 < w i)
    (F : RefreshTests M (boxWalk M hw).moves m l) (H : ℝ) :
    (boxWalk M hw).PositiveCutoffs ∧ massRegular M ∧
      refreshBackwardRegular M (boxWalk M hw).moves H ∧
      refreshCovarianceRegular M (boxWalk M hw).moves F H :=
  (boxWalk M hw).regularity ((boxWalk M hw).invariant_moves (boxWalk_reversible M hw)) F H

end NestedSampling.RefreshSchedule
