module

public import PriorMass
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # Strict destination rejection for general refreshment moves -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace NestedSampling
variable {d : ℕ}

/-- Draw from the unconstrained transition at the physical seed. A rejected
destination leaves that seed unchanged, including at a tied survivor. -/
def refreshStep (M : Model d) (R : Kernel (Point d) (Point d)) (a : ℝ)
    (f : Point d → ℝ) (x : Point d) : ℝ :=
  ∫ y, if M.mass y < a then f y else f x ∂R x

/-- The head of the list acts first on particles, so its operator acts last
on the terminal test. The empty list gives the identity. -/
def refreshProduct (M : Model d) (Rs : List (Kernel (Point d) (Point d))) (a : ℝ)
    (f : Point d → ℝ) : Point d → ℝ :=
  Rs.foldr (fun R g => refreshStep M R a g) f

end NestedSampling
