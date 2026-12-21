module

public import ClockLogTails

/-! # Simultaneous cutoff positivity from the expected historical record

The closed-cut estimate used in G5.47 also holds at mass zero. Its finite-event
version needs no choice of horizon, so a countable intersection covers the row. -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace NestedSampling
variable {d : ℕ}

/-- At every event, a nonpositive current cutoff would put at least one unit
of the historical record in a prior-null closed cut. -/
theorem ae_currentMass_pos_of_record (M : Model d) (n : ℕ) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, ∀ k, 0 < currentMass M n ω k := by
  refine ae_all_iff.mpr fun k => ?_
  have h := runLaw_real_currentMass_le_growth M n k (a := 0) (by simp)
  rw [mul_zero] at h
  rw [ae_iff]
  simpa [not_lt, ← measureReal_eq_zero_iff] using le_antisymm h measureReal_nonneg

/-- Both clocks have positive mass inputs simultaneously, including the
initial revealed mass and all finite indices of the uncapped run. -/
theorem positiveCutoffs_of_record (M : Model d) : PositiveCutoffs M := by
  intro n
  filter_upwards [ae_currentMass_pos_of_record M n] with ω hω
  intro k
  refine ⟨hω k, ?_⟩
  cases k with
  | zero => simp [revealedMass]
  | succ k =>
    rw [ProofPlan.revealedMass_succ M M.likelihood_lt_iff_mass_lt n ω k]
    exact hω k

end NestedSampling
