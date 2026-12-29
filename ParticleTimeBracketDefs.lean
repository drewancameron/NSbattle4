module

public import ParticleTimeClosureDefs
public import ParticleMeshMomentGrid

/-! # A finite cube and its truncation budget

The row grid uses the scaled remaining weight at the deterministic index.
The limiting cube uses the fixed mass u. -/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory ProbabilityTheory Filter Set Topology
namespace ParticleReview.Shrinking.TimeClosure
variable {d : ℕ}

def rowGrid (M : Model d) (p u : ℝ) (j n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  meshGrid p (meshWidth j) (meshSize j) (population n * remainingWeight n (meshIndex u n))
    (fun a => meshTotal M a n ω (meshIndex u n))

def budget (M : Model d) (x : Point d) (p u l : ℝ) (j : ℕ) : ℝ :=
  Real.exp (l * u - ((j:ℝ)+1)^(p⁻¹) * meshExponent M x l)

end ParticleReview.Shrinking.TimeClosure
