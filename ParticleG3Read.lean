module

public import ParticleG3Matrix
public import ParticleFamilyHit

/-! # G3. Observation times for a mixed list of reports

Read each cut score at its own capped strict clearance. Each completed total
keeps the specified deterministic time, including an endpoint off the grid.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

def g3ReadTime (H : ℝ) (i : G3Kind) (b : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  match i with
  | .cut => hitTime S H b n ω
  | .total => b

theorem g3ReadTime_mem {H b : ℝ} (hb : b ∈ Icc 0 H) (i : G3Kind)
    (n : ℕ) (ω : Noise M.toSamplerData n) : g3ReadTime S H i b n ω ∈ Icc 0 H := by
  cases i with
  | cut => exact hitTime_mem S (hb.1.trans hb.2) b n ω
  | total => exact hb

theorem completed_g3ReadTime (H b : ℝ) (i : G3Kind) (n : ℕ) (ω : Noise M.toSamplerData n) :
    completed n (g3ReadTime S H i b n ω) =
      match i with
      | .cut => hit S H b n ω
      | .total => completed n b := by
  cases i <;> simp [g3ReadTime, hitTime, completed_grid]

end ParticleReview
