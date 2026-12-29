module

public import Challenge
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # A smooth ridge in a two-dimensional prior

The conditional width in the second coordinate is the reciprocal
of the height, with an extra Gaussian factor in the first coordinate.
The height grows much faster than the marginal density decays.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real NestedSampling
namespace ParticleReview.Shrinking

def trapHeight (t : ℝ) : ℝ := exp ((t - 1/2)^4)

def trapDensity (x : Point 2) : ℝ :=
  trapHeight (x 0) * exp (-((exp ((x 0)^2) * trapHeight (x 0) * x 1)^2))

theorem trapHeight_pos (t : ℝ) : 0 < trapHeight t := exp_pos _

theorem trapDensity_pos (x : Point 2) : 0 < trapDensity x :=
  mul_pos (trapHeight_pos _) (exp_pos _)

end ParticleReview.Shrinking
