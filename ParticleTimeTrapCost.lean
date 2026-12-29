module

public import ParticleTimeTrapScale

/-! # Cost of the initial cloud, confinement and one inward birth

The number of possible jump times cancels the reciprocal ridge height
up to an exponential in N. The cost of the initial cloud is exponential
in N cubed and the delay is exponential in N to the fourth power.
-/

@[expose] public section
noncomputable section
open Filter Set Real NestedSampling Topology
namespace ParticleReview.Shrinking

private theorem trapStay {s C : ℝ} (hs : 17 ≤ s) (hC : 0 < C) (hc : 4*C ≤ exp s) :
    (1-C/trapHeight s) ∈ Icc (0:ℝ) 1 ∧
      1/2 ≤ (1-C/trapHeight s)^(2 * trapWait s) := by
  have hp := trapHeight_pos s
  have hb := div_pos hC hp
  have h₁ : C/trapHeight s ≤ 1 := by
    rw [div_le_one hp]
    have hx : exp s ≤ trapHeight s := by
      rw [trapHeight,exp_le_exp]
      obtain ⟨a,ha,rfl⟩ := exists_nonneg_add_of_le hs
      rw [← sub_nonneg]; ring_nf; positivity
    linarith
  refine ⟨⟨sub_nonneg.mpr h₁,sub_le_self _ hb.le⟩,?_⟩
  have h₂ : (trapWait s : ℝ) * (C / trapHeight s) ≤ 1/4 := by
    refine (mul_le_mul_of_nonneg_right (trapWait_upper s) hb.le).trans ?_
    rw [exp_neg,show trapHeight s * (exp s)⁻¹ * (C / trapHeight s) = C / exp s by
      field_simp]
    exact (div_le_iff₀ (exp_pos s)).mpr (by linarith)
  rw [sub_eq_add_neg]
  refine le_trans ?_ (one_add_mul_le_pow (by linarith : -2 ≤ -(C / trapHeight s)) _)
  push_cast
  linarith

theorem trap_cost {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∀ᶠ n in atTop, let s := population n
      1 - C / trapHeight s ∈ Icc (0:ℝ) 1 ∧
      ∀ A B : ℝ, exp (-10*s^2) ≤ A → exp (-10*(s-1)^2) ≤ B →
        exp (-s^3 * 50) ≤ A^(n+2) * (trapWait s : ℝ) *
          (1-C/trapHeight s)^(2*trapWait s) * (c*B / trapHeight s) := by
  filter_upwards [trap_population_atTop.eventually_ge_atTop 17,
    trap_population_atTop.eventually_ge_atTop (4*C),
    trap_population_atTop.eventually_ge_atTop (-log (c/2))] with n hn hn' hn''
  let s := population n
  change 17 ≤ s at hn
  obtain ⟨hr,hr'⟩ := trapStay hn hC (hn'.trans (by linarith [add_one_le_exp s]))
  refine ⟨hr,fun A B hA hB => ?_⟩
  have hA' : exp (s*(-10*s^2)) ≤ A^(n+2) := by
    have he : s = ((n+2 : ℕ) : ℝ) := by simp [s,population]
    rw [show exp (s*(-10*s^2)) = exp (-10*s^2)^(n+2) from
      (congrArg (fun r => exp (r*(-10*s^2))) he).trans (exp_nat_mul _ _)]
    exact pow_le_pow_left₀ (exp_pos _).le hA _
  have hab := mul_le_mul hA' (trapWait_lower hn)
    (mul_pos (trapHeight_pos _) (exp_pos _)).le
    (pow_nonneg ((exp_pos _).le.trans hA) _)
  have hd := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB hc.le) (trapHeight_pos s).le
  refine le_trans ?_ (mul_le_mul (mul_le_mul hab hr' (by norm_num)
    (mul_nonneg (pow_nonneg ((exp_pos _).le.trans hA) _) (by positivity))) hd
    (div_nonneg (mul_pos hc (exp_pos _)).le (trapHeight_pos s).le)
    (mul_nonneg (mul_nonneg (pow_nonneg ((exp_pos _).le.trans hA) _) (by positivity))
      (pow_nonneg hr.1 _)))
  have hp := trapHeight_pos s
  change -log (c/2) ≤ s at hn''
  calc
    exp (-s^3 * 50) ≤ exp (s*(-10*s^2)) * exp (-2*s) * (c/2) * exp (-10*(s-1)^2) := by
      rw [← exp_log (half_pos hc),← exp_add,← exp_add,← exp_add,exp_le_exp]
      have he : -s^3*50 ≤ s*(-10*s^2) + -2*s + -s + -10*(s-1)^2 := by
        obtain ⟨a,ha,he⟩ := exists_nonneg_add_of_le hn
        rw [← he,← sub_nonneg]; ring_nf; positivity
      linarith only [he,hn'']
    _ = _ := by field_simp; ring

end ParticleReview.Shrinking
