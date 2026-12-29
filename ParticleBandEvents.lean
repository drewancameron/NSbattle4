module

public import ParticleBandArrival
public import ParticleBandBounds
public import ParticleBandHazard

/-! # Entrance budgets, historical misses and live absence at the physical hit -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t w : ℕ → ℝ} {τ ε : ℝ} {x : Point d}
  {A : ℕ → Set (Point d)}

/-- Prior volume times the leading number of births. -/
def bandBudget (δ : ℕ → ℝ) (n : ℕ) (D : Set (Point d)) : ℝ :=
  population n * M.prior.real D * log (1 / δ n)

/-- No live point has visited the set, including initialization and the final replacement. -/
def bandAvoid (δ : ℕ → ℝ) (n : ℕ) (D : Set (Point d)) : ℝ :=
  (runLaw M.toSamplerData n).real {ω | ω ∈ occupancyMissed M D n
    (stopIndex M.toSamplerData n ω (δ n))}

/-- No live point is in the set at the physical hit. Earlier visits are allowed. -/
def bandAbsent (δ : ℕ → ℝ) (n : ℕ) (D : Set (Point d)) : ℝ :=
  (runLaw M.toSamplerData n).real {ω | ∀ i, live M.toSamplerData n ω
    (stopIndex M.toSamplerData n ω (δ n)) i ∉ D}

theorem bandAvoid_le_absent (δ : ℕ → ℝ) (n : ℕ) (D : Set (Point d)) :
    bandAvoid M δ n D ≤ bandAbsent M δ n D :=
  measureReal_mono fun _ h => h _ le_rfl

end ParticleReview.Shrinking
