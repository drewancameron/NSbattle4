module

public import ParticleTimeWideBase
public import ParticleTimeHoldDefs

/-! # Raising the live minimum to a level with a chance of rejection -/

@[expose] public section
noncomputable section
open NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) (ε : ℝ) (n : ℕ) (i : Label n) (ω : Noise M.toSamplerData n)
  (j : ℕ)

def wideBest : Prop :=
  M.likelihood (live M.toSamplerData n ω j i) = highest M n ω j

def wideReady : Prop :=
  ∀ a : Label n, ε ≤ holdCDF M (live M.toSamplerData n ω j i)
    (M.likelihood (live M.toSamplerData n ω j a))

open scoped Classical in
def wideTarget : Set (Point d) :=
  if wideReady M ε n i ω j then {y | M.likelihood y = M.likelihood (live M.toSamplerData n ω j i)}
  else {y | M.likelihood y ≤ M.likelihood (live M.toSamplerData n ω j i) ∧
    ε ≤ holdCDF M (live M.toSamplerData n ω j i) (M.likelihood y)}

def wideBirth : Prop :=
  birth M.toSamplerData n ω (j+1) ∈ wideTarget M ε n i ω j

end ParticleReview.Shrinking
