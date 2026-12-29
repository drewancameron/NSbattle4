module

public import ParticleMirrorIntegral
import all ParticleMirrorIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # The strict variance bounds for one rank reflection -/

@[expose] public section
noncomputable section
open MeasureTheory Real Set
namespace ParticleReview

def mirrorD (u : ℝ) : ℝ :=
  3/2 * exp u - 2/5 * exp (2*u) - 1/10 * exp (-3*u) - 1

theorem continuous_mirrorD : Continuous mirrorD := by unfold mirrorD; fun_prop

theorem mirrorVariance_eq (b : ℝ) :
    mirrorD b + (∫ u in (0:ℝ)..b, mirrorD u) = mirrorTotal b - b := by
  have h₁ : IntervalIntegrable (fun δ => 3/2 * exp δ) volume 0 b :=
    (continuous_const.mul continuous_exp).intervalIntegrable _ _
  have hi (a c : ℝ) : IntervalIntegrable (fun δ => a * exp (c*δ)) volume 0 b :=
    (continuous_const.mul (continuous_const.mul continuous_id).rexp).intervalIntegrable _ _
  unfold mirrorD
  rw [intervalIntegral.integral_sub ((h₁.sub (hi _ _)).sub (hi _ _)) intervalIntegrable_const,
    intervalIntegral.integral_sub (h₁.sub (hi _ _)) (hi _ _),
    intervalIntegral.integral_sub h₁ (hi _ _)]
  simp only [intervalIntegral.integral_const_mul,integral_exp,exp_zero,
    mirror_exp_int (by norm_num : (2:ℝ) ≠ 0),mirror_exp_int (by norm_num : (-3:ℝ) ≠ 0),
    intervalIntegral.integral_const,smul_eq_mul,mirrorTotal]
  ring

theorem mirrorVariance_zero : mirrorTotal 0 - 0 = 0 := by norm_num [mirrorTotal]

theorem mirrorVariance_log_two : mirrorTotal (log 2) - log 2 = 151/120 - log 2 := by
  rw [mirrorTotal_log_two]

theorem hasDerivAt_mirrorTotal (u : ℝ) : HasDerivAt mirrorTotal (mirrorDensity u) u := by
  have h (c : ℝ) : HasDerivAt (fun x => exp (c*x) - 1) (exp (c*u) * c) u := by
    simpa using (((hasDerivAt_id' u).const_mul c).exp.sub_const 1)
  rw [mirrorDensity_eq]
  convert (((Real.hasDerivAt_exp u).sub_const 1).const_mul 3 |>.sub
    ((h 2).const_mul (3/5))).sub ((h (-3)).div_const 15) using 1
  · rfl
  ring

private theorem density_bounds {u : ℝ} (hu : 0 < u) (hB : u ≤ log 2) :
    1 < mirrorDensity u ∧ mirrorDensity u < 2 := by
  let x := exp u
  have h : 1 < x := one_lt_exp_iff.mpr hu
  have h2 : x ≤ 2 := (exp_le_exp.mpr hB).trans_eq (exp_log (by norm_num))
  have hx : 0 < x := exp_pos _
  have he : exp (-3*u) = (x^3)⁻¹ := by
    rw [neg_mul,exp_neg,show (3:ℝ) = (3:ℕ) by norm_num,exp_nat_mul]
  rw [mirrorDensity_eq,he,two_mul,exp_add]
  change 1 < 3*x - 6/5 * (x*x) + 1/5 * (x^3)⁻¹ ∧
    3*x - 6/5 * (x*x) + 1/5 * (x^3)⁻¹ < 2
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr h2),
      show 0 < (x^3)⁻¹ by positivity]
  · have heq : 2 - (3*x - 6/5 * (x*x) + 1/5 * (x^3)⁻¹) =
        (x-1)^3 * (6*x^2+3*x+1) / (5*x^3) := by field_simp; ring
    apply sub_pos.mp
    rw [heq]
    have hx' := sub_pos.mpr h
    positivity

/-- The scalar variance formula is positive and strictly below the ideal Poisson value,
including at the self-pairing terminal cut. -/
theorem mirrorVariance_bounds {b : ℝ} (hb : 0 < b) (hB : b ≤ Real.log 2) :
    0 < mirrorTotal b - b ∧ mirrorTotal b - b < b := by
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope mirrorTotal mirrorDensity hb
    (fun x _ => (hasDerivAt_mirrorTotal x).continuousAt.continuousWithinAt)
    (fun x _ => hasDerivAt_mirrorTotal x)
  have hz : mirrorTotal 0 = 0 := by simpa using mirrorVariance_zero
  rw [hz,sub_zero,sub_zero] at he
  obtain ⟨hl,hr⟩ := density_bounds hu.1 (hu.2.le.trans hB)
  rw [he] at hl hr
  constructor <;> linarith [(lt_div_iff₀ hb).mp hl,(div_lt_iff₀ hb).mp hr]

end ParticleReview
