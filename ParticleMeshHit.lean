module

public import ParticleLateStopEndpoint
public import ParticleShrinkingGaussian
public import PopulationBalance

/-! # Rescaled ranks on the population mesh

The moment averages over labels after the specified event, keeping every copy.
The deterministic index is the lower mesh point for log(N/u). -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Real Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

def meshIndex (u : ℝ) (n : ℕ) : ℕ := completed n (log (population n) + -log u)

def meshMoment (p : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) : ℝ :=
  liveMean M.toSamplerData n ω k (fun x => (population n * M.mass x)^p)

end ParticleReview.Shrinking
