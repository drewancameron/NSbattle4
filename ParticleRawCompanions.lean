module

public import ParticleRawLiveTransfer
public import ParticleRawTaylor

/-! # All adaptive companion estimates on the same row -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
namespace ParticleReview
variable {d m l : ℕ} {M : Model d} {κ H : ℝ} {A : AdaptiveRule M}

/-- The strict moving cut at the current time supplies both mass and
clock companions. The live trace correction is omitted at time zero. -/
theorem rawCompanions (F : Tests M m l) (hκ : 0 < κ) (hH : 0 ≤ H)
    (hA : A = rawRule M κ ∨ A = rawOracleRule M κ) : RawCompanions A F H := by
  refine ⟨fun i => ?_,fun h => ?_, fun h => ?_, raw_logTaylor_error M hκ hH hA⟩
  · obtain ⟨B,hB⟩ := F.bounded_base i
    have h := (raw_liveComparison hκ hH hA (F.continuous_base i) hB).vanishesInL2
    simp only [VanishesInL2,errorNorm,A.supError_live_eq]
    exact h
  · simp only [A.scaled_one]
    cases h
    · exact (raw_massComparison hκ hH hA .current).vanishesInL2
    · exact (raw_massComparison hκ hH hA .revealed).vanishesInL2
  · simp only [A.scaled_one]
    cases h
    · exact (raw_clockComparison hκ hH hA .current).vanishesInL2
    · exact (raw_clockComparison hκ hH hA .revealed).vanishesInL2

end ParticleReview
