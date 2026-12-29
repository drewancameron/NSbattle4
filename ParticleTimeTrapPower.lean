module

public import ParticleTimeTrapPotential
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # A family of smooth potentials for reciprocal exponents

At likelihood exponent 1/k, the negative log likelihood differs from
the original one by at most one. Raising the shifted potential to an
integer power retains smoothness and the Hessian lower bound.
-/

@[expose] public section
noncomputable section
open Real NestedSampling
namespace ParticleReview.Shrinking

def trapPowerV (k : ℕ) (x : Point 2) : ℝ := 2 * ((1+trapV x / 2)^k - 1)

theorem trapPowerV_smooth (k : ℕ) : ContDiff ℝ 3 (trapPowerV k) :=
  contDiff_const.mul (((contDiff_const.add (trapV_smooth.div_const 2)).pow k).sub contDiff_const)

theorem trapPowerV_nonneg (k : ℕ) (x : Point 2) : 0 ≤ trapPowerV k x :=
  mul_nonneg zero_le_two (sub_nonneg.mpr (one_le_pow₀
    (le_add_of_nonneg_right (div_nonneg (trapV_nonneg x) zero_le_two))))

theorem trapPowerV_zero (k : ℕ) : trapPowerV k 0 = 0 := by
  simp [trapPowerV,trapV_zero]

theorem trapPowerV_bounds {k : ℕ} (hk : 0 < k) (x : Point 2) :
    trapV x / 2 ≤ (trapPowerV k x / 2) ^ ((k:ℝ)⁻¹) ∧
      (trapPowerV k x / 2) ^ ((k:ℝ)⁻¹) ≤ 1 + trapV x / 2 := by
  have hx : 0 ≤ trapV x / 2 := div_nonneg (trapV_nonneg x) zero_le_two
  have hv : (trapV x / 2)^k ≤ trapPowerV k x / 2 := by
    have h := pow_add_pow_le zero_le_one hx hk.ne'
    rw [one_pow] at h
    unfold trapPowerV
    linarith only [h]
  constructor
  · exact (Real.pow_rpow_inv_natCast hx hk.ne').ge.trans
      (Real.rpow_le_rpow (by positivity) hv (by positivity))
  · have h : trapPowerV k x / 2 ≤ (1 + trapV x / 2)^k := by unfold trapPowerV; linarith
    exact (Real.rpow_le_rpow (div_nonneg (trapPowerV_nonneg k x) zero_le_two) h
      (by positivity : 0 ≤ (k:ℝ)⁻¹)).trans_eq (Real.pow_rpow_inv_natCast (by positivity) hk.ne')

private theorem trapPowerV_line (x w : Point 2) (t : ℝ) :
    HasDerivAt (fun s : ℝ => x + s • w) w t := by
  simpa using ((hasDerivAt_id' t).smul_const w).const_add x

private theorem trapPowerV_base (x w : Point 2) (t : ℝ) :
    HasDerivAt (fun s : ℝ => 1 + trapV (x + s • w) / 2)
      (fderiv ℝ trapV (x + t • w) w / 2) t :=
  (((trapV_smooth.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt t
    (trapPowerV_line x w t)).div_const 2).const_add 1

private theorem trapPowerV_slope (k : ℕ) (x w : Point 2) (t : ℝ) :
    fderiv ℝ (trapPowerV k) (x + t • w) w =
      k * (1 + trapV (x + t • w) / 2)^(k-1) * fderiv ℝ trapV (x + t • w) w := by
  have h : HasDerivAt (fun s : ℝ => trapPowerV k (x + s • w))
      (fderiv ℝ (trapPowerV k) (x + t • w) w) t :=
    ((trapPowerV_smooth k).differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt t
      (trapPowerV_line x w t)
  rw [h.unique ((((trapPowerV_base x w t).pow k).sub_const 1).const_mul 2)]
  ring

private theorem trapPowerV_second (k : ℕ) (x w : Point 2) :
    fderiv ℝ (fderiv ℝ (trapPowerV k)) x w w =
      k * ((k-1:ℕ):ℝ) * (1 + trapV x / 2)^(k-2) * (fderiv ℝ trapV x w)^2 / 2 +
      k * (1 + trapV x / 2)^(k-1) * fderiv ℝ (fderiv ℝ trapV) x w w := by
  have hd (f : Point 2 → ℝ) (hf : ContDiff ℝ 3 f) :
      HasDerivAt (fun s : ℝ => fderiv ℝ f (x + s • w) w)
        (fderiv ℝ (fderiv ℝ f) x w w) 0 := by
    have hDV := (hf.fderiv_right (m := 1) (by decide)).differentiable (by decide)
    simpa [Function.comp_def] using
      ((hDV _).hasFDerivAt.comp_hasDerivAt 0 (trapPowerV_line x w 0)).clm_apply
        (hasDerivAt_const 0 w)
  have h := hd _ (trapPowerV_smooth k)
  simp_rw [trapPowerV_slope] at h
  have h' := (((trapPowerV_base x w 0).pow (k-1)).const_mul (k:ℝ)).mul (hd _ trapV_smooth)
  have he := h.unique h'
  simp only [Pi.pow_apply,zero_smul,add_zero,Nat.sub_sub] at he
  rw [he]
  ring

theorem trapPowerV_hessian {k : ℕ} (hk : 0 < k) :
    ∃ c : ℝ, 0 < c ∧ ∀ x w : Point 2, c * ‖w‖ ^ 2 ≤
      (fderiv ℝ (fderiv ℝ (trapPowerV k)) x w) w := by
  obtain ⟨c,hc,h⟩ := trapV_hessian
  refine ⟨c,hc,fun x w => ?_⟩
  rw [trapPowerV_second]
  have hx : 1 ≤ 1 + trapV x / 2 := le_add_of_nonneg_right (div_nonneg (trapV_nonneg x) zero_le_two)
  have hp := zero_lt_one.trans_le hx
  refine le_add_of_nonneg_of_le (by positivity) ((h x w).trans ?_)
  exact le_mul_of_one_le_left ((by positivity : 0 ≤ c * ‖w‖^2).trans (h x w))
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hk) (one_le_pow₀ hx))

end ParticleReview.Shrinking
