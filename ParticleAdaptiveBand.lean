module

public import ParticleAdaptiveMesh
public import ParticleAdaptiveGaussianEnvelope
public import ParticleAdaptiveOrbit

/-! # A deterministic family containing every selected schedule on the horizon -/

@[expose] public section
noncomputable section
open NestedSampling
open scoped MatrixOrder Matrix.Norms.L2Operator
namespace ParticleReview
variable {d : ℕ} (M : Model d) {c C H : ℝ}

theorem gaussianSelects {m : ℝ} (hm : 0 < m) (hmC : m ≤ C)
    {S : AdaptiveRule M} (h : InGaussianBand M S m C H) :
    S.Selects (gaussianWalkFamily M hm hmC) H := by
  intro n k hk X o
  obtain ⟨B,hB,he⟩ := h hk X o
  exact ⟨⟨B,hB⟩,he⟩

/-- The same deterministic word class is available for both physical rows. -/
def clippedFamily (hc : 0 < c) (hcC : c ≤ C) (hH : 0 ≤ H) :
    WalkFamily M (covarianceInterval d (Real.exp (-2*H/d)*c) C) :=
  gaussianWalkFamily M (mul_pos (Real.exp_pos _) hc) (bandLower_le hc hcC hH)

theorem clippedSelects (hc : 0 < c) (hcC : c ≤ C) (κ : ℝ) (hH : 0 ≤ H) :
    (clippedRule M c C κ).Selects (clippedFamily M hc hcC hH) H :=
  gaussianSelects M (mul_pos (Real.exp_pos _) hc) (bandLower_le hc hcC hH)
    (clippedRule_band M hc hcC κ hH)

theorem oracleSelects (hc : 0 < c) (hcC : c ≤ C) (κ : ℝ) (hH : 0 ≤ H) :
    (oracleRule M c C κ).Selects (clippedFamily M hc hcC hH) H :=
  gaussianSelects M (mul_pos (Real.exp_pos _) hc) (bandLower_le hc hcC hH)
    (oracleRule_band M hc hcC κ hH)

end ParticleReview
