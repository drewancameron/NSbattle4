module

public import ParticleBandBase

/-! # Deterministic bridge from completed rank totals to the cutoff band

Both statements hold on every stream at every completed event.
The lower endpoint is weak and the upper endpoint strict, as in
`rankTotal_bridge`. A label tied at the test rank lies outside the strict cut. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ}

/-- Two completed rank totals within `B*w` of their cuts `r₀ ∓ A*w`, with the
remaining weight within `w` of `r₀` and `B+1 < A`, trap the current maximum
rank in `[r₀ - A*w, r₀ + A*w)`. -/
theorem band_bridge (M : Model d) {n : ℕ} (ω : Noise M.toSamplerData n) (k : ℕ)
    {r₀ w B A : ℝ} (hw : 0 < w) (hA : B + 1 < A)
    (hv : |remainingWeight n k - r₀| < w)
    (hl : |gridTotal (.gaussian M) (rankMark M (r₀ - A * w)) n ω k - (r₀ - A * w)| < B * w)
    (hu : |gridTotal (.gaussian M) (rankMark M (r₀ + A * w)) n ω k - (r₀ + A * w)| < B * w) :
    r₀ - A * w ≤ currentMass M n ω k ∧ currentMass M n ω k < r₀ + A * w := by
  have hg : (B + 1) * w < A * w := mul_lt_mul_of_pos_right hA hw
  rw [abs_lt] at hv hl hu
  rw [← RefreshSchedule.gaussian_currentMass]
  constructor
  · refine le_of_not_gt fun h => ?_
    have := (rankTotal_bridge (RefreshSchedule.gaussian M) (r₀ - A * w) n ω k).1.mp h
    linarith
  · refine (rankTotal_bridge (RefreshSchedule.gaussian M) (r₀ + A * w) n ω k).1.mpr ?_
    linarith

/-- The weighted fraction of live labels at rank at least `a` is the positive
part of the remaining weight minus the completed strict rank total. -/
theorem band_fraction_identity (M : Model d) (a : ℝ) (n : ℕ)
    (ω : Noise M.toSamplerData n) (k : ℕ) :
    (1 - liveMean M.toSamplerData n ω k (rankMark M a)) * remainingWeight n k =
      max 0 (remainingWeight n k - gridTotal (.gaussian M) (rankMark M a) n ω k) := by
  have hv : 0 < remainingWeight n k := Real.exp_pos _
  rw [← RefreshSchedule.gaussian_liveMean,
    (rankTotal_bridge (RefreshSchedule.gaussian M) a n ω k).2]
  rcases le_total 1 (gridTotal (.gaussian M) (rankMark M a) n ω k / remainingWeight n k) with h|h
  · rw [min_eq_left h, sub_self, zero_mul, max_eq_left (sub_nonpos.mpr ((one_le_div hv).mp h))]
  · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr ((div_le_one hv).mp h)), sub_mul, one_mul,
      div_mul_cancel₀ _ hv.ne']

end ParticleReview.Shrinking
