module

public import ParticleBandBase
public import ParticleE2
public import ParticleE2Peak

/-! # Response of a shrinking rank count to a birth at time s -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real NestedSampling Set
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) (x : Point d)

/-- Attenuation of the error in the completed total from time s onward. -/
def bandDamping (s : ℝ) := exp (-(∫ u in Ioi s, 1 - rareHolding M u x))

/-- Coefficient for a birth innovation in the unweighted count. -/
def bandResponse (s : ℝ) := r s * bandDamping M x s

/-- Initial variance and the contribution of the first J sweeps. -/
def bandVariance (J : ℕ) :=
  rareDecay M x 0 + ∫ s in Ioo 0 (J:ℝ), r s * rareDecay M x s

end ParticleReview.Shrinking
