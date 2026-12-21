module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Target B. Comparison of the deterministic variance equation

At fixed terminal log mass b, v is the live variance of the terminal
response and a is its parent-child covariance. The argument starts from
their integral equation. No differentiability of the covariance is used. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace ParticleReview

structure ScaleEquation (b : ℝ) (v a : ℝ → ℝ) : Prop where
  iv : IntegrableOn v (Ioo 0 b)
  ia : IntegrableOn a (Ioo 0 b)
  nonneg : ∀ s ∈ Icc 0 b, 0 ≤ v s
  abs_le : ∀ s ∈ Icc 0 b, |a s| ≤ v s
  eqn : ∀ s ∈ Icc 0 b, v s = ∫ u in Ioo s b, 1 + 2 * a u - v u

/-- The initial variance plus the integrated variance of the innovations. -/
def scaleVariance (b : ℝ) (v : ℝ → ℝ) := v 0 + ∫ s in Ioo 0 b, v s

def scaleProfile (c u : ℝ) := ∫ y in (0:ℝ)..u, Real.exp ((2*c-1)*y)

variable {b s t c l ρ : ℝ} {v a : ℝ → ℝ}

theorem scaleProfile_eq (hc : 2*c-1 ≠ 0) (u : ℝ) :
    scaleProfile c u = (Real.exp ((2*c-1)*u) - 1)/(2*c-1) := by
  rw [scaleProfile,intervalIntegral.integral_comp_mul_left Real.exp hc, integral_exp,
    mul_zero,Real.exp_zero,smul_eq_mul,div_eq_inv_mul]

theorem scaleProfile_half (u : ℝ) : scaleProfile (1/2) u = u := by
  norm_num [scaleProfile]

theorem scaleProfile_nonneg (c : ℝ) (hs : 0 ≤ s) : 0 ≤ scaleProfile c s :=
  intervalIntegral.integral_nonneg hs (fun _ _ => (Real.exp_pos _).le)

theorem scaleProfile_le (hc : c < 1/2) (u : ℝ) : scaleProfile c u ≤ 1/(1-2*c) := by
  have hn : 2*c-1 < 0 := by linarith
  rw [scaleProfile_eq hn.ne,div_le_iff_of_neg hn]
  have he : 1 / (1 - 2*c) * (2*c-1) = -1 := by
    rw [show 2*c-1 = -(1-2*c) by ring,mul_neg,div_mul_cancel₀ _ (by linarith)]
  rw [he]
  linarith [Real.exp_pos ((2*c-1)*u)]

namespace ScaleEquation

theorem iv_interval (h : ScaleEquation b v a) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    IntervalIntegrable v volume s t :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hst).mpr
    (h.iv.mono_set (Ioo_subset_Ioo hs ht))

theorem ia_interval (h : ScaleEquation b v a) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    IntervalIntegrable a volume s t :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hst).mpr
    (h.ia.mono_set (Ioo_subset_Ioo hs ht))

theorem terminal (h : ScaleEquation b v a) (hb : 0 ≤ b) : v b = 0 := by
  simpa using h.eqn b ⟨hb,le_rfl⟩

private theorem forcing_int (h : ScaleEquation b v a) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    IntervalIntegrable (fun u => 1 + 2 * a u - v u) volume s t :=
  (intervalIntegrable_const.add ((h.ia_interval hs hst ht).const_mul 2)).sub
    (h.iv_interval hs hst ht)

theorem difference (h : ScaleEquation b v a) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    v s - v t = ∫ u in s..t, 1 + 2 * a u - v u := by
  have he (u : ℝ) (hu : u ∈ Icc 0 b) : v u = ∫ y in u..b, 1 + 2 * a y - v y := by
    rw [intervalIntegral.integral_of_le hu.2,integral_Ioc_eq_integral_Ioo]
    exact h.eqn u hu
  rw [he s ⟨hs,hst.trans ht⟩,he t ⟨hs.trans hst,ht⟩,
    ← intervalIntegral.integral_add_adjacent_intervals (h.forcing_int hs hst ht)
      (h.forcing_int (hs.trans hst) ht le_rfl), add_sub_cancel_right]

/-- Integrate after multiplying by exp((2c-1)(u-s)). The endpoint at t
remains in the formula, so it applies also before the scale bounds start. -/
theorem integratingFactor (h : ScaleEquation b v a) (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ b) (c : ℝ) :
    v s = Real.exp ((2*c-1)*(t-s)) * v t +
      ∫ u in s..t, Real.exp ((2*c-1)*(u-s)) * (1 + 2 * (a u - c * v u)) := by
  let F u := 1 + 2 * a u - v u
  let U u := v s - ∫ y in s..u, F y
  let E u := Real.exp ((2*c-1)*(u-s))
  have hF : IntervalIntegrable F volume s t := h.forcing_int hs hst ht
  have hU : AbsolutelyContinuousOnInterval U s t :=
    contDiffOn_const.absolutelyContinuousOnInterval.sub
      (hF.absolutelyContinuousOnInterval_intervalIntegral (c := s) (by simp))
  have hE : AbsolutelyContinuousOnInterval E s t :=
    (show ContDiffOn ℝ 1 E (uIcc s t) by unfold E; fun_prop).absolutelyContinuousOnInterval
  have he (u : ℝ) (hu : u ∈ Icc s t) : U u = v u := by
    unfold U F
    rw [← h.difference hs hu.1 (hu.2.trans ht), sub_sub_cancel]
  have hd (u : ℝ) : HasDerivAt E (E u * (2*c-1)) u := by
    simpa only [mul_one,E] using (((hasDerivAt_id' u).sub_const s).const_mul (2*c-1)).exp
  have heq : ∀ᵐ u, u ∈ uIoc s t → deriv (fun y => E y * U y) u =
      -(E u * (1 + 2 * (a u - c * v u))) := by
    filter_upwards [hF.ae_hasDerivAt_integral] with u hu hut
    have hu' := uIoc_subset_uIcc hut
    have huD : HasDerivAt U (-F u) u := (hu hu' s (by simp)).const_sub (v s)
    rw [uIcc_of_le hst] at hu'
    convert ((hd u).mul huD).deriv using 1
    rw [he u hu']
    unfold F
    ring
  have hi := (hE.fun_mul hU).integral_deriv_eq_sub
  rw [intervalIntegral.integral_congr_ae heq,intervalIntegral.integral_neg,
    he t ⟨hst,le_rfl⟩,he s ⟨le_rfl,hst⟩,show E s = 1 by simp [E],one_mul] at hi
  unfold E at hi
  linarith only [hi]

private theorem weighted_int (h : ScaleEquation b v a) (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ b) (c : ℝ) :
    IntervalIntegrable (fun u => Real.exp ((2*c-1)*(u-s)) * (1 + 2 * (a u - c * v u)))
      volume s t := by
  have hi := ((h.ia_interval hs hst ht).sub ((h.iv_interval hs hst ht).const_mul c)).const_mul 2
  exact (intervalIntegrable_const.add hi).continuousOn_mul (by fun_prop)

private theorem integral_weight (s t c : ℝ) :
    (∫ u in s..t, Real.exp ((2*c-1)*(u-s))) = scaleProfile c (t-s) := by
  rw [intervalIntegral.integral_comp_sub_right (fun y => Real.exp ((2*c-1)*y)),sub_self]
  rfl

theorem lower (h : ScaleEquation b v a) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ b)
    (hl : ∀ u ∈ Icc s t, l * v u ≤ a u) :
    Real.exp ((2*l-1)*(t-s)) * v t + scaleProfile l (t-s) ≤ v s := by
  rw [h.integratingFactor hs hst ht l,← integral_weight]
  apply add_le_add_right
  apply intervalIntegral.integral_mono_on hst (by apply Continuous.intervalIntegrable; fun_prop)
    (h.weighted_int hs hst ht l)
  intro u hu
  exact le_mul_of_one_le_right (Real.exp_pos _).le (by linarith only [hl u hu])

theorem upper (h : ScaleEquation b v a) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ b)
    (hρ : ∀ u ∈ Icc s t, a u ≤ ρ * v u) :
    v s ≤ Real.exp ((2*ρ-1)*(t-s)) * v t + scaleProfile ρ (t-s) := by
  rw [h.integratingFactor hs hst ht ρ,← integral_weight]
  apply add_le_add_right
  apply intervalIntegral.integral_mono_on hst (h.weighted_int hs hst ht ρ)
    (by apply Continuous.intervalIntegrable; fun_prop)
  intro u hu
  exact mul_le_of_le_one_right (Real.exp_pos _).le (by linarith only [hρ u hu])

/-- Pointwise comparison on the late interval, including its two endpoints. -/
theorem comparison (h : ScaleEquation b v a) (ht : 0 ≤ t) (hs : s ∈ Icc t b)
    (hband : ∀ u ∈ Icc t b, a u ∈ Icc (l * v u) (ρ * v u)) :
    v s ∈ Icc (scaleProfile l (b-s)) (scaleProfile ρ (b-s)) := by
  have hs' := ht.trans hs.1
  have h₁ := h.lower hs' hs.2 le_rfl (l := l)
    (fun u hu => (hband u ⟨hs.1.trans hu.1,hu.2⟩).1)
  have h₂ := h.upper hs' hs.2 le_rfl (ρ := ρ)
    (fun u hu => (hband u ⟨hs.1.trans hu.1,hu.2⟩).2)
  simp only [h.terminal (hs'.trans hs.2),mul_zero,zero_add] at h₁ h₂
  exact ⟨h₁,h₂⟩

end ScaleEquation
end ParticleReview
