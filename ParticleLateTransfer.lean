module

public import ParticlePayoffScalar

/-! # Fixed-time approximation for a late signed total

The reference horizon is sent to infinity after the population. The
comparison is on the original row at the root-population scale.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d}

def LateApprox (S : RefreshSchedule M) (f : Point d → ℝ)
    (Y : ∀ n, Noise M.toSamplerData n → ℝ) : Prop :=
  (∀ n, Measurable (Y n)) ∧
  (∀ n, MemLp (Y n) 2 (runLaw M.toSamplerData n)) ∧
  ∀ ε : ℝ, 0 < ε → ∀ᶠ l : ℕ in atTop, ∀ᶠ n in atTop,
    lpNorm (fun ω => Real.sqrt (population n) * (Y n ω - totalAt S l f n ω))
      2 (runLaw M.toSamplerData n) ≤ ε

end ParticleReview.Shrinking
