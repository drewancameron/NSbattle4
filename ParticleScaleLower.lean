module

public import ParticleScaleGrowth

/-! # Target B. Critical and supercritical variance lower bounds

The critical case integrates the linear profile. In the supercritical case
the initial variance alone suffices, because the covariance inequality
bounds the decay across the fixed early interval. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
namespace ParticleReview

variable {b t l : ℝ} {v a : ℝ → ℝ}

namespace ScaleEquation

theorem quadratic_lower (h : ScaleEquation b v a) (ht : 0 ≤ t) (htb : t ≤ b)
    (hl : ∀ u ∈ Icc t b, (1/2) * v u ≤ a u) :
    (b-t)^2 / 2 ≤ scaleVariance b v := by
  have he (s : ℝ) (hs : s ∈ Icc t b) : b-s ≤ v s := by
    have h₁ := h.lower (ht.trans hs.1) hs.2 le_rfl (l := 1/2)
      (fun u hu => hl u ⟨hs.1.trans hu.1,hu.2⟩)
    simpa only [h.terminal (ht.trans htb),mul_zero,zero_add,scaleProfile_half] using h₁
  have hi := intervalIntegral.integral_mono_on htb
    ((show Continuous (fun s : ℝ => b-s) by fun_prop).intervalIntegrable t b)
    (h.iv_interval ht htb le_rfl) he
  rw [intervalIntegral.integral_comp_sub_left (fun x => x),integral_id,sub_self] at hi
  exact le_trans (by simpa using hi) (h.late_le_variance ht htb)

/-- At any finite level the response at time t survives back to zero with
a factor at least exp(-3t), even in the absence of early positivity. -/
theorem initial_lower (h : ScaleEquation b v a) (ht : 0 ≤ t) (htb : t ≤ b)
    (hl : ∀ u ∈ Icc t b, l * v u ≤ a u) :
    Real.exp (-3*t) * scaleProfile l (b-t) ≤ scaleVariance b v := by
  have h₁ := h.lower ht htb le_rfl hl
  rw [h.terminal (ht.trans htb),mul_zero,zero_add] at h₁
  have h₂ := h.lower le_rfl ht htb (l := -1) (fun u hu => by
    rw [neg_one_mul]
    exact (_root_.abs_le.mp (h.abs_le u ⟨hu.1,hu.2.trans htb⟩)).1)
  rw [sub_zero,show 2*(-1:ℝ)-1 = -3 by norm_num] at h₂
  refine le_trans (mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le) ?_
  refine le_trans ((le_add_of_nonneg_right (scaleProfile_nonneg (-1) ht)).trans h₂) ?_
  exact le_add_of_nonneg_right (setIntegral_nonneg measurableSet_Ioo
    (fun u hu => h.nonneg u ⟨hu.1.le,hu.2.le⟩))

theorem exponential_lower (h : ScaleEquation b v a) (ht : 0 ≤ t) (hl : 1/2 < l)
    (hb : t + 1/(2*l-1) ≤ b) (ha : ∀ u ∈ Icc t b, l * v u ≤ a u) :
    (Real.exp (-3*t) * Real.exp (-(2*l-1)*t) / (2*(2*l-1))) *
      Real.exp ((2*l-1)*b) ≤ scaleVariance b v := by
  have hk : 0 < 2*l-1 := by linarith
  have htb : t ≤ b := (le_add_of_nonneg_right (by positivity : 0 ≤ 1/(2*l-1))).trans hb
  refine le_trans ?_ (h.initial_lower ht htb ha)
  rw [scaleProfile_eq hk.ne']
  have hx : 1 ≤ (2*l-1)*(b-t) := by
    rw [mul_comm,← div_le_iff₀ hk]
    linarith
  have he : 2 ≤ Real.exp ((2*l-1)*(b-t)) := by
    linarith [Real.add_one_le_exp ((2*l-1)*(b-t))]
  have hmul : Real.exp (-(2*l-1)*t) * Real.exp ((2*l-1)*b) =
      Real.exp ((2*l-1)*(b-t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  field_simp
  rw [show -(t * (2*l-1)) = -(2*l-1)*t by ring, hmul]
  linarith only [he]

end ScaleEquation

theorem scaleExponentialGrowth {V : ℝ → ℝ} (ht : 0 ≤ t) (hl : 1/2 < l)
    (h : ∀ b : ℝ, t ≤ b → ∃ v a, ScaleEquation b v a ∧ V b = scaleVariance b v ∧
      ∀ s ∈ Icc t b, l * v s ≤ a s) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ b in atTop, C * Real.exp ((2*l-1)*b) ≤ V b := by
  have hk : 0 < 2*l-1 := by linarith
  refine ⟨Real.exp (-3*t) * Real.exp (-(2*l-1)*t) / (2*(2*l-1)), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop t,eventually_ge_atTop (t + 1/(2*l-1))] with b hb hb'
  obtain ⟨v,a,he,hV,ha⟩ := h b hb
  rw [hV]
  exact he.exponential_lower ht hl hb' ha

end ParticleReview
