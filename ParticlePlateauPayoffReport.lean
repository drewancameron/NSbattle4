module

public import ParticleClearance

/-! # The completed total and joint survival covariance for bin edges -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
namespace ParticleReview.Plateau
variable {d : ℕ}

/-- At time H evaluate the completed total with the strict bin cut at b. -/
def cutReport (M : Model d) {H : ℝ} (hH : 0 ≤ H) (b : ℝ) : Report d H :=
  Report.total ⟨H, hH, le_rfl⟩ (cutTest M (r b) (fun _ => 1))
    (Measurable.ite (measurableSet_lt M.measurable_mass measurable_const)
      measurable_const measurable_const)
    ⟨1, fun _ => by unfold cutTest; split <;> simp⟩

/-- The joint clock covariance is multiplied by both survival masses.
Both strict survival reports use the same schedule and the same row. -/
def survivalCov {M : Model d} (S : RefreshSchedule M) (b c : ℝ) : ℝ :=
  r b * r c * refreshXiCov M S.moves b (cutTest M (r b) (fun _ => 1))
    c (cutTest M (r c) (fun _ => 1))

end ParticleReview.Plateau
