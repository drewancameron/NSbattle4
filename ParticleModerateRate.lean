module

public import ParticleModerateScale

/-! # Scalar moderate deviations

The coordinate X is already on the central-limit scale. These estimates
give upper bounds outside a ball and lower bounds in any open interval
for X/h at speed h². All events use outer probability.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace ParticleReview.Moderate

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

structure MDP (μ : ∀ n, Measure (Ω n)) (h : ℕ → ℝ)
    (X : ∀ n, Ω n → ℝ) (V : ℝ) : Prop where
  pos : 0 < V
  upper : ∀ x : ℝ, 0 < x → ∀ r : ℝ, r < x^2 / (2*V) →
    ∀ᶠ n in atTop, (μ n).real {ω | x * h n ≤ |X n ω|} ≤ Real.exp (-r*h n^2)
  lower : ∀ x : ℝ, ∀ δ : ℝ, 0 < δ → ∀ r : ℝ, x^2/(2*V) < r →
    ∀ᶠ n in atTop, Real.exp (-r*h n^2) ≤ (μ n).real {ω | |X n ω - x * h n| < δ * h n}

/-- Quadratic log moment generating function, stated using multiplicative
bounds to avoid logarithms of exceptional probabilities. -/
def QuadraticMGF (μ : ∀ n, Measure (Ω n)) (h : ℕ → ℝ)
    (X : ∀ n, Ω n → ℝ) (V : ℝ) : Prop :=
  ∀ θ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    Integrable (fun ω => Real.exp (θ*h n*X n ω)) (μ n) ∧
    Real.exp ((θ^2*V/2-ε)*h n^2) ≤ (∫ ω, Real.exp (θ*h n*X n ω) ∂μ n) ∧
    (∫ ω, Real.exp (θ*h n*X n ω) ∂μ n) ≤ Real.exp ((θ^2*V/2+ε)*h n^2)

end ParticleReview.Moderate
