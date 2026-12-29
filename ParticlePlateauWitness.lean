module

public import Challenge
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # An auxiliary smooth model for every positive number of attempts

The plane with density exp(-‖x‖²)/π and quadratic potential provides the
uniform mass coordinate used to realize a finite prior. The density has a
finite second moment by comparison with a broader Gaussian. -/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory Real
namespace ParticleReview.Plateau

private theorem gaussian_integral {b : ℝ} (hb : 0 < b) :
    (∫ x : Point 2, exp (-b * ‖x‖ ^ 2)) = π / b := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  norm_num [Point, finrank_euclideanSpace]

private theorem gaussian_integrable {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : Point 2 => exp (-b * ‖x‖ ^ 2)) volume := by
  by_contra h
  exact (div_pos pi_pos hb).ne' ((gaussian_integral hb).symm.trans (integral_undef h))

theorem gaussian_normalized :
    (∫⁻ x : Point 2, ENNReal.ofReal (exp (-(‖x‖ ^ 2)) / π)) = 1 := by
  have hi : Integrable (fun x : Point 2 => exp (-(‖x‖ ^ 2)) / π) volume := by
    simpa using (gaussian_integrable zero_lt_one).div_const π
  have he : (∫ x : Point 2, exp (-(‖x‖ ^ 2))) = π := by
    simpa using gaussian_integral zero_lt_one
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun _ => (div_pos (exp_pos _) pi_pos).le), integral_div, he, div_self pi_pos.ne',
    ENNReal.ofReal_one]

theorem gaussian_moment :
    Integrable (fun x : Point 2 => ‖x‖ ^ 2 * (exp (-(‖x‖ ^ 2)) / π)) volume := by
  apply ((gaussian_integrable (b := 1 / 2) (by norm_num)).const_mul (2 / π)).mono'
    (by fun_prop)
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ 2 * exp (‖x‖ ^ 2 / 2) * (exp (-(‖x‖ ^ 2)) / π) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith [Real.add_one_le_exp (‖x‖ ^ 2 / 2)]
    _ = 2 / π * exp (-(1 / 2) * ‖x‖ ^ 2) := by
      rw [show -(1 / 2 : ℝ) * ‖x‖ ^ 2 = ‖x‖ ^ 2 / 2 + -(‖x‖ ^ 2) by ring, exp_add]
      ring

theorem quadratic_hessian (x w : Point 2) :
    2 * ‖w‖ ^ 2 ≤ (fderiv ℝ (fderiv ℝ (fun y : Point 2 => ‖y‖ ^ 2)) x w) w := by
  rw [fderiv_norm_sq]
  change _ ≤ (fderiv ℝ (⇑((2:ℕ) • (innerSL ℝ (E := Point 2)))) x w) w
  rw [ContinuousLinearMap.fderiv, smul_apply,
    smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, two_smul,
    two_mul]

/-- A fixed auxiliary model with exactly the requested attempt count. -/
def witness (T : ℕ) (hT : 0 < T) : Model 2 where
  dim := le_rfl
  p x := exp (-(‖x‖ ^ 2)) / π
  p_smooth := (contDiff_norm_sq ℝ).neg.exp.div_const π
  p_pos _ := div_pos (exp_pos _) pi_pos
  normalized := gaussian_normalized
  moment := gaussian_moment
  V x := ‖x‖ ^ 2
  V_smooth := contDiff_norm_sq ℝ
  V_nonneg _ := sq_nonneg _
  minimum_zero := ⟨0, by simp⟩
  hessian := ⟨2, by norm_num, quadratic_hessian⟩
  b := 1
  b_pos := zero_lt_one
  S := 1
  S_pos := Matrix.PosDef.one
  T := T
  T_pos := hT

end ParticleReview.Plateau
