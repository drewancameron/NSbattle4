module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Scalar integrals for rank reflection

These formulas check the integration step given the proposed orbit
responses for 0 ≤ t ≤ log 2. The algebraic continuation uses oriented
integrals for any real endpoint. There is no identification here of a
sampler kernel, finite-row bias or one-sided derivative. -/

@[expose] public section
noncomputable section
open MeasureTheory Real
namespace ParticleReview

/-- Twice the parent-child product averaged over the paired and remaining ranks. -/
def mirrorDensity (δ : ℝ) : ℝ :=
  2 * ((2 * exp (-δ) - 1) * exp (2*δ) +
    2 * ∫ u in 0..δ, exp (-u) * exp (2*(δ-u)) * sinh u * cosh u)

/-- Proposed total at the terminal time. -/
def mirrorTotal (t : ℝ) : ℝ :=
  3 * (exp t - 1) - 3/5 * (exp (2*t) - 1) - (exp (-3*t) - 1)/15

private theorem mirror_exp_int {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    (∫ u in 0..t, exp (c*u)) = c⁻¹ * (exp (c*t) - 1) := by
  rw [intervalIntegral.integral_comp_mul_left exp hc, integral_exp, mul_zero, exp_zero, smul_eq_mul]

private theorem mirror_pair (δ u : ℝ) :
    exp (-u) * exp (2*(δ-u)) * sinh u * cosh u =
      exp (2*δ) / 4 * (exp (-1*u) - exp (-5*u)) := by
  rw [sinh_eq,cosh_eq]
  calc
    _ = (exp (-u) * exp (2*(δ-u)) * exp u * exp u -
          exp (-u) * exp (2*(δ-u)) * exp (-u) * exp (-u))/4 := by ring
    _ = (exp (2*δ) * exp (-1*u) - exp (2*δ) * exp (-5*u))/4 := by
      simp only [← exp_add]
      ring_nf
    _ = _ := by ring

/-- Closed form for the density under the proposed orbit response. -/
theorem mirrorDensity_eq (δ : ℝ) :
    mirrorDensity δ = 3 * exp δ - 6/5 * exp (2*δ) + 1/5 * exp (-3*δ) := by
  have hi (c : ℝ) : IntervalIntegrable (fun u => exp (c*u)) volume 0 δ :=
    (continuous_const.mul continuous_id).rexp.intervalIntegrable _ _
  simp_rw [mirrorDensity,mirror_pair]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub (hi _) (hi _),
    mirror_exp_int (by norm_num : (-1:ℝ) ≠ 0), mirror_exp_int (by norm_num : (-5:ℝ) ≠ 0),
    neg_one_mul]
  have h₁ : exp (2*δ) * exp (-δ) = exp δ := by rw [← exp_add]; congr 1; ring
  have h₂ : exp (2*δ) * exp (-5*δ) = exp (-3*δ) := by rw [← exp_add]; congr 1; ring
  rw [← h₁,← h₂]
  ring

/-- The integral in the independent reflection check equals the proposed
total. This scalar identity includes both endpoints of [0, log 2]. -/
theorem mirrorDensity_integral (t : ℝ) :
    (∫ δ in 0..t, mirrorDensity δ) = mirrorTotal t := by
  have h₁ : IntervalIntegrable (fun δ => 3 * exp δ) volume 0 t :=
    (continuous_const.mul continuous_exp).intervalIntegrable _ _
  have hi (a c : ℝ) : IntervalIntegrable (fun δ => a * exp (c*δ)) volume 0 t :=
    (continuous_const.mul (continuous_const.mul continuous_id).rexp).intervalIntegrable _ _
  simp_rw [mirrorDensity_eq]
  rw [intervalIntegral.integral_add (h₁.sub (hi _ _)) (hi _ _),
    intervalIntegral.integral_sub h₁ (hi _ _)]
  simp only [intervalIntegral.integral_const_mul, integral_exp, exp_zero,
    mirror_exp_int (by norm_num : (2:ℝ) ≠ 0), mirror_exp_int (by norm_num : (-3:ℝ) ≠ 0),
    mirrorTotal]
  ring

private theorem mirror_exp_log : exp (-3 * log 2) = 1/8 := by
  rw [neg_mul,exp_neg,show (3:ℝ) = (3:ℕ) by norm_num,exp_nat_mul,exp_log (by norm_num)]
  norm_num

theorem mirrorTotal_log_two : mirrorTotal (log 2) = 151/120 := by
  rw [mirrorTotal,mirror_exp_log,two_mul,exp_add,exp_log (by norm_num)]
  norm_num

/-- Integral appearing in the candidate derivative jump at log 2. -/
theorem mirrorJump_integral :
    (∫ δ in 0..log 2, 2 * (exp δ + exp (-3*δ))) = 31/12 := by
  have hi : IntervalIntegrable (fun δ => exp (-3*δ)) volume 0 (log 2) :=
    (continuous_const.mul continuous_id).rexp.intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (continuous_exp.intervalIntegrable _ _) hi,
    integral_exp,mirror_exp_int (by norm_num : (-3:ℝ) ≠ 0),mirror_exp_log,
    exp_log (by norm_num),exp_zero]
  norm_num

end ParticleReview
