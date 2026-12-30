module

public import ParticleIntrinsicReentry

/-! # Energy of a labelled cloud for a radial tail -/

@[expose] public section
noncomputable section
open NestedSampling
namespace ParticleReview.Intrinsic

/-- The squared sum controls the live mean, the sum of squares controls
the parent contribution and the last term pays for fresh proposals. -/
def tailEnergy {E : Type*} {n : ℕ} (F : E → ℝ) (d : ℝ) (X : Label n → E) : ℝ :=
  (∑ i, F (X i))^2 + (∑ i, F (X i)^2) + population n * d

end ParticleReview.Intrinsic
