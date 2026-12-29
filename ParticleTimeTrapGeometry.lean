module

public import ParticleTimeTrapPotential
public import ParticleTimeTrapBox

/-! # Likelihood separation across two nearby prior boxes

The first coordinates differ by about one. In the outer box the
negative log likelihood exceeds the exponential of the fourth power
of the left endpoint. In the inner box use the right endpoint and
absorb the quadratic term.
-/

@[expose] public section
noncomputable section
open Real NestedSampling
namespace ParticleReview.Shrinking
variable {s : ℝ}

private theorem trap_norm_sq (x : Point 2) : ‖x‖^2 = (x 0)^2 + (x 1)^2 := by
  simp only [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Real.norm_eq_abs,sq_abs]

theorem trapV_outer (hs : 17 ≤ s) (x : Point 2) (hx : x ∈ trapBox s) :
    exp (s^4) ≤ trapV x / 2 := by
  have hu := exp_le_exp.mpr (pow_le_pow_left₀ (by linarith : 0 ≤ s) hx.1.1 4)
  have hb := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 17) (hs.trans hx.1.1) 2
  rw [trapV,trap_norm_sq]
  linarith only [hu,hb,sq_nonneg (x 1)]

theorem trapV_inner (hs : 17 ≤ s) (y : Point 2) (hy : y ∈ trapBox (s-1)) :
    trapV y / 2 ≤ 2 * exp ((s-3/4)^4) := by
  have h₁ : 1 ≤ y 0 := by linarith only [hs,hy.1.1]
  have h₂ : y 0 ≤ s-3/4 := by
    linarith only [hy.1.2,trapWidth_small (show 16 ≤ s-1 by linarith)]
  have hu := exp_le_exp.mpr (pow_le_pow_left₀ (zero_le_one.trans h₁) h₂ 4)
  have hv := pow_le_pow_left₀ hy.2.1 (hy.2.2.trans (trapThin_small _)) 2
  rw [trapV,trap_norm_sq]
  linarith only [hu,hv,add_one_le_exp ((y 0)^4),
    pow_le_pow_right₀ h₁ (by decide : 2 ≤ 4),sq_nonneg (y 0)]

theorem trapBox_geometry (hs : 17 ≤ s) (x : Point 2) (hx : x ∈ trapBox s)
    (y : Point 2) (hy : y ∈ trapBox (s-1)) :
    ‖y-x‖ ≤ 2 ∧ trapV x / 2 ≥ exp (s^4) ∧ trapV y / 2 ≤ 2 * exp ((s-3/4)^4) := by
  refine ⟨?_,trapV_outer hs x hx,trapV_inner hs y hy⟩
  have h₀ : |y 0 - x 0| ≤ 5/4 := by
    rw [abs_le]
    constructor
    · linarith only [hx.1.2,hy.1.1,trapWidth_small (show 16 ≤ s by linarith)]
    · linarith only [hx.1.1,hy.1.2,trapWidth_small (show 16 ≤ s-1 by linarith)]
  have h₁ : |y 1 - x 1| ≤ 1 := by
    rw [abs_le]
    constructor
    · linarith only [hy.2.1,hx.2.2,trapThin_small s]
    · linarith only [hx.2.1,hy.2.2,trapThin_small (s-1)]
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_two).mp
  rw [trap_norm_sq]
  change (y 0-x 0)^2 + (y 1-x 1)^2 ≤ (2:ℝ)^2
  rw [← sq_abs (y 0-x 0),← sq_abs (y 1-x 1)]
  linarith only [pow_le_pow_left₀ (abs_nonneg _) h₀ 2,pow_le_pow_left₀ (abs_nonneg _) h₁ 2]

end ParticleReview.Shrinking
