module

public import ParticleGrowingDrift
public import RefreshBackward
public import ParticleGrowingMesh

/-! # Local drift statement on a sequence of logarithmic grids

The Borel extension of G4.51–53 fixes the mark before removing the exceptional set of physical times.
The centered record in the statement is at the left endpoint. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NestedSampling
open scoped Topology
namespace ParticleReview.Growing
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

def LocalDriftConvergence (K : ∀ n, Width n) (H : ℝ) (f : Point d → ℝ) : Prop :=
  ∀ᵐ s ∂volume.restrict (Ioo 0 H), Tendsto (fun n => lpNorm (fun ω =>
    predictiveDrift S (K n) ω (completed (K n) s) f -
      centeredRecord S (K n) ω (completed (K n) s) (refreshBackwardGenerator M S.moves s f))
        2 (runLaw M (K n))) atTop (𝓝 0)

end ParticleReview.Growing
