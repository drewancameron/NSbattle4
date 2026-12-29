module

public import ParticleE2
public import ParticleE2Acceptance
public import ParticleE2Peak

/-! # Deterministic functions for the proposed Laplace exponent

These definitions are analytical. Identifying the distribution of a
rescaled rank total requires a separate stochastic comparison. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) (x : Point d)

def meshScale (s : ℝ) : ℝ := exp (-s - ∫ v in Ioi s, 1 - rareHolding M v x)

def meshLoss (u s : ℝ) : ℝ := u * meshScale M x s / (1 + u * meshScale M x s)

def meshExponent (u : ℝ) : ℝ := meshLoss M x u 0 +
  ∫ s in Ioi 0, exp s * (1 - rareHolding M s x) * meshLoss M x u s

end ParticleReview.Shrinking
