module

public import ParticleRedrawBellman

/-! # The initial mean and strict upward bias at population two

For a fixed first rank at or above the threshold, taking the second
rank to be one in the Bellman identity gives the full integral over
the next draw. Below the threshold the accepted high-rank identity
gives the corresponding constant. The two terms in high a 1 cancel. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real
namespace ParticleReview
open Redraw
variable {a : ℝ}

def redrawBias (a : ℝ) :=
  a * ((1-a)/(1+a) - ∫ x in Ioo a 1, exp ((x-a)/2) / (1+x))

private theorem redraw_section (ha : a ∈ Ioo (0:ℝ) 1) {x : ℝ} (hx : x ∈ Ioo a 1) :
    (∫ y in Ioo (0:ℝ) 1, redrawValue a x y) = 2 * low a x := by
  have hx0 := (ha.1.trans hx.1).le
  have h := redrawValue_bellman ha hx0 hx.2.le le_rfl ha.2.le
  rw [redrawValue_sorted hx0 hx.2.le le_rfl ha.2.le,ite_eq_right hx.1.not_gt] at h
  refine Eq.trans ?_ h.symm
  apply setIntegral_congr_fun measurableSet_Ioo
  intro y hy
  simp only [ite_eq_left hy.2]

private theorem redraw_mean_low (ha : a ∈ Ioo (0:ℝ) 1) :
    (∫ x in Ioo (0:ℝ) 1, ∫ y in Ioo (0:ℝ) 1, redrawValue a x y) = 4 * low a 1 := by
  let f := fun x => ∫ y in Ioo (0:ℝ) 1, redrawValue a x y
  have h₁ : EqOn f (fun _ => 2 * high a 1) (Ioo 0 a) := by
    intro x hx
    simpa only [sub_self,sub_zero] using accepted_high ha hx.1.le hx.2 le_rfl ha.2.le
  have h₂ : EqOn f (fun x => 2 * low a x) (Ioo a 1) := fun _ hx => redraw_section ha hx
  have i₁ : IntervalIntegrable f volume 0 a :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ha.1.le).mpr
      ((integrableOn_const measure_Ioo_lt_top.ne).congr_fun h₁.symm measurableSet_Ioo)
  have i₂ : IntervalIntegrable f volume a 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ha.2.le).mpr
      (((intervalIntegrable_iff_integrableOn_Ioo_of_le ha.2.le).mp
        (((low_continuous a).intervalIntegrable _ _).const_mul 2)).congr_fun h₂.symm measurableSet_Ioo)
  change (∫ x in Ioo (0:ℝ) 1, f x) = _
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals i₁ i₂,
    intervalIntegral.integral_of_le ha.1.le,intervalIntegral.integral_of_le ha.2.le,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo h₁,setIntegral_congr_fun measurableSet_Ioo h₂,
    setIntegral_const,volume_real_Ioo,sub_zero,max_eq_left ha.1.le,smul_eq_mul,
    integral_const_mul,low_integral ha.1 ha.2.le]
  ring

/-- The two independent normalized ranks have Lebesgue law on (0,1). -/
theorem redrawValue_mean (ha : a ∈ Ioo (0:ℝ) 1) :
    (∫ x in Ioo (0:ℝ) 1, ∫ y in Ioo (0:ℝ) 1, redrawValue a x y) - a = redrawBias a := by
  have he : EqOn (density a) (fun x => exp ((x-a)/2) / (1+x)) (Ioo a 1) := by
    intro x hx
    rw [density,max_eq_right (ha.1.trans hx.1).le]
  rw [redraw_mean_low ha,low,intervalIntegral.integral_of_le ha.2.le,
    integral_Ioc_eq_integral_Ioo,setIntegral_congr_fun measurableSet_Ioo he,redrawBias]
  have hp := ha.1
  field_simp
  ring

/-- The integrand is strictly below its left endpoint value at every
point to the right of a, including the endpoint one. -/
theorem redrawBias_pos (ha : a ∈ Ioo (0:ℝ) 1) : 0 < redrawBias a := by
  have ha0 := ha.1
  let f := fun x => exp ((x-a)/2) / (1+x)
  have hc : ContinuousOn f (Icc a 1) := by
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    exact (add_pos zero_lt_one (ha0.trans_le hx.1)).ne'
  have hh (x) (hx : x ∈ Ioc a 1) : f x < 1/(1+a) := by
    have hx0 := ha0.trans hx.1
    have h := add_one_lt_exp (show (a-x)/2 ≠ 0 by linarith [hx.1])
    have h' := mul_lt_mul_of_pos_left h (add_pos zero_lt_one hx0)
    have ht : 1+a < (1+x)*exp ((a-x)/2) := by
      exact lt_of_le_of_lt (by nlinarith [hx.1,hx.2]) h'
    unfold f
    rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul,
      show (x-a)/2 = -((a-x)/2) by ring,exp_neg,inv_mul_lt_iff₀ (exp_pos _),mul_comm]
    exact ht
  have hi := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt ha.2
    hc continuousOn_const (fun x hx => (hh x hx).le)
    ⟨1,⟨ha.2.le,le_rfl⟩,hh _ ⟨ha.2,le_rfl⟩⟩
  rw [intervalIntegral.integral_of_le ha.2.le,integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_const,smul_eq_mul,mul_one_div] at hi
  exact mul_pos ha.1 (sub_pos.mpr hi)

end ParticleReview
