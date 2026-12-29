module

public import ParticleLateStopControl
public import ParticleLateCritical

/-! # A quantitative condition on marked totals inside a vanishing cut

A rate exponent γ below one trades against the likelihood deficit
exponent 2b/d. Only cuts above a threshold depending on D are needed.
All marks are chosen outside probability. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

/-- At the mass scale A the tolerated root-population error is D A^γ.
The assumption is restricted to cuts with 2 D A^γ ≤ √N A. -/
def SmallCutRate (γ : ℝ) : Prop :=
  ∀ {A : ℕ → ℝ}, Tendsto A atTop (𝓝 0) → ∀ {D η : ℝ}, 0 < D → 0 < η →
    (∀ᶠ n in atTop, 0 < A n ∧ 2 * D ≤ Real.sqrt (population n) * (A n)^(1-γ)) →
    ∀ᶠ n in atTop, SmallCutBound M n (A n) (D * (A n)^γ) η

theorem smallCutRate_zero : SmallCutRate M 0 := by
  intro A hA D η hD hη _
  simpa only [Real.rpow_zero,mul_one,SmallCutBound] using gaussian_small_cut M hA hD hη

end ParticleReview.Shrinking
