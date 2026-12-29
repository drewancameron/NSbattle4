module

public import ParticleFloorRaw
public import ParticleFloorPhysical

/-! # All positive integer moments on the raw empirical rows

Only the original smooth model, a positive multiplier and a fixed
nonnegative horizon are required. The defensive floor belongs to the
comparison proof. The physical algorithm still uses identity fallback
at singularity and has no upper eigenvalue bound. -/

@[expose] public section
noncomputable section
open NestedSampling
namespace ParticleReview
variable {d : ℕ} (M : Model d) {κ H : ℝ}

theorem raw_moments (hκ : 0 < κ) (hH : 0 ≤ H) : (rawRule M κ).FloorMoments H :=
  raw_floorMoments M κ hH (raw_cutoff_moments M hκ hH) (raw_recordCut_moments M hκ hH)

theorem raw_moments_both (hκ : 0 < κ) (hH : 0 ≤ H) {S : AdaptiveRule M}
    (hS : S = rawRule M κ ∨ S = rawOracleRule M κ) : S.FloorMoments H := by
  rcases hS with rfl | rfl
  · exact raw_moments M hκ hH
  · exact rawOracle_floorMoments M hκ hH

end ParticleReview
