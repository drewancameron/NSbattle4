module

public import Challenge
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # A smooth potential with rapid growth along one coordinate

Compute the Hessian on a line. The exponential term contributes
a nonnegative multiple of the squared first coordinate of the direction.
The quadratic term gives the uniform lower bound everywhere.
-/

@[expose] public section
noncomputable section
open Real NestedSampling
open scoped RealInnerProductSpace
namespace ParticleReview.Shrinking

def trapV (x : Point 2) : ℝ := ‖x‖^2 + 2 * (exp ((x 0)^4) - 1)

theorem trapV_smooth : ContDiff ℝ 3 trapV := by
  have hp : ContDiff ℝ 3 (fun x : Point 2 => x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  exact (contDiff_norm_sq ℝ).add (contDiff_const.mul
    (((hp.pow 4).exp).sub contDiff_const))

theorem trapV_nonneg (x : Point 2) : 0 ≤ trapV x :=
  add_nonneg (sq_nonneg _) (mul_nonneg zero_le_two
    (sub_nonneg.mpr (one_le_exp (by positivity))))

theorem trapV_zero : trapV 0 = 0 := by simp [trapV]

private theorem trapV_line (x w : Point 2) (t : ℝ) :
    HasDerivAt (fun s : ℝ => x + s • w) w t := by
  simpa using ((hasDerivAt_id' t).smul_const w).const_add x

private theorem trapV_coord (x w : Point 2) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (x + s • w) 0) (w 0) t :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt).comp_hasDerivAt t
    (trapV_line x w t)

private theorem trapV_slope (x w : Point 2) (t : ℝ) :
    fderiv ℝ trapV (x + t • w) w = 2 * ⟪x + t • w,w⟫ +
      2 * (exp (((x+t • w) 0)^4) * (4 * ((x+t • w) 0)^3 * w 0)) := by
  have h : HasDerivAt (fun s : ℝ => trapV (x + s • w))
      (fderiv ℝ trapV (x + t • w) w) t :=
    (trapV_smooth.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt t
      (trapV_line x w t)
  have h' := (trapV_line x w t).norm_sq.add
    ((((trapV_coord x w t).pow 4).exp.sub_const 1).const_mul 2)
  simpa using h.unique h'

theorem trapV_hessian_apply (x w : Point 2) :
    (fderiv ℝ (fderiv ℝ trapV) x w) w = 2 * ‖w‖ ^ 2 +
      2 * exp ((x 0)^4) * (16 * (x 0)^6 + 12 * (x 0)^2) * (w 0)^2 := by
  have hDV := (trapV_smooth.fderiv_right (m := 1) (by decide)).differentiable (by decide)
  have h : HasDerivAt (fun s : ℝ => fderiv ℝ trapV (x + s • w) w)
      (fderiv ℝ (fderiv ℝ trapV) x w w) 0 := by
    simpa [Function.comp_def] using
      ((hDV _).hasFDerivAt.comp_hasDerivAt 0 (trapV_line x w 0)).clm_apply (hasDerivAt_const 0 w)
  simp_rw [trapV_slope] at h
  have h₀ := ((trapV_line x w 0).inner ℝ (hasDerivAt_const 0 w)).const_mul 2
  have h₁ := ((trapV_coord x w 0).pow 4).exp
  have h₂ := (((trapV_coord x w 0).pow 3).const_mul 4).mul_const (w 0)
  have he := h.unique (h₀.add ((h₁.mul h₂).const_mul 2))
  norm_num [real_inner_self_eq_norm_sq] at he
  rw [he]
  ring

theorem trapV_hessian : ∃ c : ℝ, 0 < c ∧ ∀ x w : Point 2,
    c * ‖w‖ ^ 2 ≤ (fderiv ℝ (fderiv ℝ trapV) x w) w := by
  refine ⟨2,two_pos,fun x w => ?_⟩
  rw [trapV_hessian_apply]
  exact le_add_of_nonneg_right (by positivity)

end ParticleReview.Shrinking
