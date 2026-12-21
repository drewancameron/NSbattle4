module

public import ParticleMirrorIntegral
import all ParticleMirrorIntegral

/-! # Reflection above log 2, conditional on the two orbit formulas

The scalar integral has a different pairing cutoff above log 2. We
compare its continuation with the earlier formula, using oriented
integrals for both. We do not identify a kernel or a finite-row bias. -/

@[expose] public section
noncomputable section
open MeasureTheory Real
namespace ParticleReview

/-- Last time at which the worse partner can still be active. -/
def mirrorExit (t : ℝ) : ℝ := -log (1 - exp (-t))

/-- Twice the proposed parent-child product averaged over ranks up to exit. -/
def mirrorRightDensity (t l s : ℝ) : ℝ :=
  2 * ((exp s - 1) * exp (2*(t-s)) +
    2 * ∫ u in 0..(l-s), exp (-u) * exp (2*((t-s)-u)) * sinh u * cosh u)

/-- Right-regime scalar formula with copying after the pairing cutoff. -/
def mirrorRightTotal (t : ℝ) : ℝ :=
  (∫ s in 0..mirrorExit t, mirrorRightDensity t (mirrorExit t) s) +
  ∫ s in mirrorExit t..t, 2 * exp (t-s)

private theorem pair_integral (δ z : ℝ) :
    (∫ u in 0..z, exp (-u) * exp (2*(δ-u)) * sinh u * cosh u) =
      exp (2*δ)/4 * (1 - exp (-z) - (1 - exp (-5*z))/5) := by
  have hi (c : ℝ) : IntervalIntegrable (fun u => exp (c*u)) volume 0 z :=
    (continuous_const.mul continuous_id).rexp.intervalIntegrable _ _
  simp_rw [mirror_pair]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub (hi _) (hi _),
    mirror_exp_int (by norm_num : (-1:ℝ) ≠ 0), mirror_exp_int (by norm_num : (-5:ℝ) ≠ 0),
    neg_one_mul]
  ring

private theorem right_density (t l s : ℝ) :
    mirrorRightDensity t l s = mirrorDensity (t-s) +
      exp (2*t) * (exp (-1*s) * (2 - 3*exp (-t) - exp (-l)) +
        exp (3*s) * ((exp (-5*l) - exp (-5*t))/5)) := by
  rw [mirrorRightDensity,mirrorDensity,pair_integral,pair_integral]
  have he₁ : exp (2*(t-s)) * exp s = exp (2*t) * exp (-1*s) := by
    rw [← exp_add,← exp_add]; congr 1; ring
  have he₂ (z) : exp (2*(t-s)) * exp (-(z-s)) = exp (2*t) * exp (-1*s) * exp (-z) := by
    simp only [← exp_add]; congr 1; ring
  have he₃ (z) : exp (2*(t-s)) * exp (-5*(z-s)) = exp (2*t) * exp (3*s) * exp (-5*z) := by
    simp only [← exp_add]; congr 1; ring
  linear_combination 2 * he₁ - 3 * he₂ t - he₂ l + he₃ l / 5 - he₃ t / 5

private theorem continuous_density : Continuous mirrorDensity := by
  simp_rw [funext mirrorDensity_eq]
  fun_prop

private theorem right_integral (t l : ℝ) :
    (∫ s in 0..l, mirrorRightDensity t l s) =
      (mirrorTotal t - mirrorTotal (t-l)) +
      exp (2*t) * ((1-exp (-l)) * (2 - 3*exp (-t) - exp (-l)) +
        ((exp (3*l)-1)/3) * ((exp (-5*l) - exp (-5*t))/5)) := by
  have hd : IntervalIntegrable (fun s => mirrorDensity (t-s)) volume 0 l :=
    (continuous_density.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
  have hi (a c : ℝ) : IntervalIntegrable (fun s => exp (c*s)*a) volume 0 l :=
    ((continuous_const.mul continuous_id).rexp.mul continuous_const).intervalIntegrable _ _
  have he : (∫ s in 0..l, mirrorDensity (t-s)) = mirrorTotal t - mirrorTotal (t-l) := by
    rw [intervalIntegral.integral_comp_sub_left mirrorDensity,sub_zero,
      ← intervalIntegral.integral_interval_sub_left (continuous_density.intervalIntegrable 0 t)
        (continuous_density.intervalIntegrable 0 (t-l)),
      mirrorDensity_integral,mirrorDensity_integral]
  simp_rw [right_density]
  rw [intervalIntegral.integral_add hd (((hi _ _).add (hi _ _)).const_mul _),he,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_add (hi _ _) (hi _ _),
    intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const,
    mirror_exp_int (by norm_num : (-1:ℝ) ≠ 0),mirror_exp_int (by norm_num : (3:ℝ) ≠ 0),
    neg_one_mul]
  ring

/-- The difference before and after the pairing cutoff, integrated exactly. -/
theorem mirrorRight_gap (t : ℝ) :
    mirrorRightTotal t - mirrorTotal t =
      exp (2*t) * ((1-exp (-mirrorExit t)) * (2 - 3*exp (-t) - exp (-mirrorExit t)) +
        ((exp (3*mirrorExit t)-1)/3) * ((exp (-5*mirrorExit t) - exp (-5*t))/5)) +
      (2 * (exp (t-mirrorExit t) - 1) - mirrorTotal (t-mirrorExit t)) := by
  rw [mirrorRightTotal,right_integral,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left exp,integral_exp,sub_self,exp_zero]
  ring

private theorem exit_eq : mirrorExit (log 2) = log 2 := by
  rw [mirrorExit,exp_neg,exp_log (by norm_num),
    show (1:ℝ) - 2⁻¹ = 2⁻¹ by norm_num,log_inv,neg_neg]

private theorem exit_derivative : HasDerivAt mirrorExit (-1) (log 2) := by
  have hp : HasDerivAt (fun t => exp (-t)) (-1/2) (log 2) := by
    convert (hasDerivAt_id' (log 2)).neg.exp using 1
    norm_num [exp_neg,exp_log]
  have hn : 1 - exp (-log 2) ≠ 0 := by norm_num [exp_neg,exp_log]
  convert ((hp.const_sub 1).log hn).neg using 1
  · rfl
  norm_num [exp_neg,exp_log]

/-- The two scalar formulas agree at their common boundary. -/
theorem mirrorRightTotal_log_two : mirrorRightTotal (log 2) = mirrorTotal (log 2) := by
  apply sub_eq_zero.mp
  rw [mirrorRight_gap,exit_eq]
  norm_num [mirrorTotal,exp_neg,exp_log]

private theorem tail_derivative :
    HasDerivAt (fun t => 2 * (exp (t-mirrorExit t) - 1) - mirrorTotal (t-mirrorExit t))
      0 (log 2) := by
  have hd := (hasDerivAt_id' (log 2)).fun_sub exit_derivative
  have h₁ := hd.exp.sub_const 1
  have h₂ := (hd.const_mul 2).exp.sub_const 1
  have h₃ := (hd.const_mul (-3)).exp.sub_const 1
  have ht := ((h₁.const_mul 3).fun_sub (h₂.const_mul (3/5))).fun_sub (h₃.div_const 15)
  convert (h₁.const_mul 2).fun_sub ht using 1
  · rfl
  norm_num [exit_eq]

private theorem main_derivative :
    HasDerivAt (fun t =>
      exp (2*t) * ((1-exp (-mirrorExit t)) * (2 - 3*exp (-t) - exp (-mirrorExit t)) +
        ((exp (3*mirrorExit t)-1)/3) * ((exp (-5*mirrorExit t) - exp (-5*t))/5)))
      (31/12) (log 2) := by
  have hi := hasDerivAt_id' (log 2)
  have hl := exit_derivative
  have ha := hl.neg.exp
  have h₁ := (ha.const_sub 1).fun_mul (((hi.neg.exp.const_mul 3).const_sub 2).fun_sub ha)
  have h₂ := (((hl.const_mul 3).exp.sub_const 1).div_const 3).fun_mul
    ((((hl.const_mul (-5)).exp).fun_sub (hi.const_mul (-5)).exp).div_const 5)
  have h₃ : exp (3 * log 2) = 8 := by
    rw [show (3:ℝ) = (3:ℕ) by norm_num,exp_nat_mul,exp_log (by norm_num)]; norm_num
  have h₅ : exp (-5 * log 2) = 1/32 := by
    rw [neg_mul,exp_neg,show (5:ℝ) = (5:ℕ) by norm_num,exp_nat_mul,exp_log (by norm_num)]
    norm_num
  have htwo : exp (2 * log 2) = 4 := by rw [two_mul,exp_add,exp_log (by norm_num)]; norm_num
  convert (hi.const_mul 2).exp.fun_mul (h₁.fun_add h₂) using 1
  simp only [Pi.neg_apply,exit_eq,h₃,h₅,htwo]
  norm_num [exp_neg,exp_log]

/-- Derivative gap at the change of regime for the two scalar continuations.
This is the right slope minus the left slope in the proposed piecewise formula. -/
theorem mirrorRight_derivative_gap :
    HasDerivAt (fun t => mirrorRightTotal t - mirrorTotal t) (31/12) (log 2) := by
  simp_rw [mirrorRight_gap]
  simpa only [add_zero] using main_derivative.fun_add tail_derivative

end ParticleReview
