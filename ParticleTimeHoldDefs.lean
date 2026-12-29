module

public import Challenge

/-! # Highest likelihood of the live labels after an event -/

@[expose] public section
noncomputable section
open NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ}

/-- The largest live likelihood, retaining every copy. -/
def highest (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n) (j : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun i => M.likelihood (live M.toSamplerData n ω j i))

end ParticleReview.Shrinking
