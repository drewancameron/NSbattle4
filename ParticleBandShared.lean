module

public import ParticleBandFluctuation

/-! # Cutoff, strict deficits and live fractions on one stopped Gaussian row -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) (δ t : ℕ → ℝ) (n : ℕ)

/-- Signed displacement of the physical maximum after the last replacement. -/
def bandMax (ω : Noise M.toSamplerData n) :=
  (currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)) - r (t n)) / bandWidth n (t n)

/-- Strict-total deficit at a rank level, measured in band widths. -/
def bandDeficit (ω : Noise M.toSamplerData n) (a : ℝ) :=
  (a - gridTotal (.gaussian M) (rankMark M a) n ω (stopIndex M.toSamplerData n ω (δ n))) /
    bandWidth n (t n)

/-- Strict-total deficit at a signed offset from the crossing. -/
def bandAt (ω : Noise M.toSamplerData n) (D : ℝ) :=
  bandDeficit M δ t n ω (r (t n) + D * bandWidth n (t n))

/-- The scaled fraction at or above the offset, including ties. -/
def bandLayer (ω : Noise M.toSamplerData n) (D : ℝ) :=
  sqrt (population n * r (t n)) *
    (1 - liveMean M.toSamplerData n ω (stopIndex M.toSamplerData n ω (δ n))
      (rankMark M (r (t n) + D * bandWidth n (t n))))

end ParticleReview.Shrinking
