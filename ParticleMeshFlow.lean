module

public import ParticleMeshBirthHistory
public import ParticleMeshJointTest
public import ParticleMeshExponent

/-! # One strict cut with prescribed terminal Laplace parameter

The time argument stops at J. The historical count always includes
initial labels and each completed birth, even after clearance. -/

@[expose] public section
noncomputable section
open MeasureTheory Real Filter NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) (x : Point d)

def meshLog (J : ℕ) (t s : ℝ) : ℝ :=
  log (1 + (exp (t * exp (-(J:ℝ))) - 1) * exp (∫ v in s..(J:ℝ), rareHolding M v x))

def meshImm (a : ℝ) (J : ℕ) (t s : ℝ) : ℝ :=
  ∫ v in s..(J:ℝ), a * exp v * (1 - rareHolding M v x) * (1 - exp (-meshLog M x J t v))

def meshCost (a : ℝ) (J : ℕ) (t s c : ℝ) : ℝ :=
  meshImm M x a J t s + c * meshLog M x J t s

def meshIntervalFlow (l a : ℝ) (J : ℕ) (t : ℝ) (n k : ℕ) (ω : Noise M.toSamplerData n) : ℂ :=
  exp (-meshCost M x (a-l) J t (min ((k:ℝ) / population n) J) (meshHistoryCount M l a n ω k))

def MeshFlowStep (a : ℝ) (J : ℕ) (t : ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, ∀ k < completed n J,
    ∀ c : ℝ, 0 ≤ c →
      let s := (k:ℝ) / population n
      let v := ((k:ℝ)+1) / population n
      let z := meshCost M x a J t s c - meshCost M x a J t v c
      let w := (rareHolding M s x * c + a * exp s * (1 - rareHolding M s x)) / population n
      let D := 1 - exp (-meshLog M x J t v)
      z ∈ Set.Icc 0 (B*(1+c)/population n) ∧ |z - D*w| ≤ ε*(1+c)/population n

end ParticleReview.Shrinking
