module

public import ParticleTimeTrapDensity
public import ParticleTimeTrapPotential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # The normalized smooth model for the delayed improvement

Use the same two-dimensional model on every row, with identity proposal
covariance and one physical Metropolis attempt per replacement.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real NestedSampling
namespace ParticleReview.Shrinking

theorem trapDensity_smooth : ContDiff ℝ 2 trapDensity := by
  have hp (i : Fin 2) : ContDiff ℝ 2 (fun x : Point 2 => x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hh : ContDiff ℝ 2 (fun x : Point 2 => trapHeight (x 0)) :=
    (((hp 0).sub contDiff_const).pow 4).exp
  exact hh.mul (((((((hp 0).pow 2).exp).mul hh).mul (hp 1)).pow 2).neg.exp)

private theorem trapDensity_integral_pos : 0 < ∫ x, trapDensity x ∂volume :=
  integral_pos_of_integrable_nonneg_nonzero trapDensity_smooth.continuous
    trapDensity_integrable (fun x => (trapDensity_pos x).le) (trapDensity_pos 0).ne'

def trapNorm : ℝ := (∫ x, trapDensity x ∂volume)⁻¹

theorem trapNorm_pos : 0 < trapNorm := inv_pos.mpr trapDensity_integral_pos

theorem trap_normalized :
    (∫⁻ x, ENNReal.ofReal (trapNorm * trapDensity x) ∂volume) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (trapDensity_integrable.const_mul trapNorm)
    (ae_of_all _ fun x => (mul_pos trapNorm_pos (trapDensity_pos x)).le),
    integral_const_mul,trapNorm,inv_mul_cancel₀ trapDensity_integral_pos.ne',ENNReal.ofReal_one]

/-- A single fixed smooth model, including the original Gaussian row law. -/
def trapModel : Model 2 where
  dim := le_rfl
  p x := trapNorm * trapDensity x
  p_smooth := contDiff_const.mul trapDensity_smooth
  p_pos x := mul_pos trapNorm_pos (trapDensity_pos x)
  normalized := trap_normalized
  moment := by
    refine (trapDensity_moment.const_mul trapNorm).congr (ae_of_all _ fun x => ?_)
    exact mul_left_comm _ _ _
  V := trapV
  V_smooth := trapV_smooth
  V_nonneg := trapV_nonneg
  minimum_zero := ⟨0,trapV_zero⟩
  hessian := trapV_hessian
  b := 1
  b_pos := one_pos
  S := 1
  S_pos := Matrix.PosDef.one
  T := 1
  T_pos := Nat.one_pos

end ParticleReview.Shrinking
