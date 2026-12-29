module

public import ParticleRedrawValue

/-! # Verification of the two-particle redraw recursion

The endpoint a belongs to the continuation region. The accepted part
is integrated first, then the rejection interval contributes the
diagonal value times its length. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real
namespace ParticleReview
namespace Redraw
variable {a x y : ℝ}

theorem high_integral (hay : a ≤ y) :
    (∫ u in Ioo a y, high a u) = 2 * high a y - (1-y+a) := by
  have h (u : ℝ) : HasDerivAt (fun v => 2 * high a v + v) (high a u) u := by
    convert! ((high_deriv a u).const_mul 2).add (hasDerivAt_id' u) using 1
    unfold high
    ring
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hay,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => h v)
      ((high_continuous a).intervalIntegrable _ _)]
  rw [show high a a = 1/2 by simp [high]; ring]
  ring

theorem low_integral (ha : 0 < a) (hax : a ≤ x) :
    (∫ u in Ioo a x, low a u) = (1+x) * low a x - a * high a x := by
  let F := fun v => (1+v) * low a v - a * high a v
  have h (u : ℝ) (hu : u ∈ uIcc a x) : HasDerivAt F (low a u) u := by
    rw [uIcc_of_le hax] at hu
    have hp := ha.trans_le hu.1
    unfold F
    convert! (((hasDerivAt_id' u).const_add 1).mul (low_deriv a u)).sub
      ((high_deriv a u).const_mul a) using 1
    · rw [density,max_eq_right hp.le]
      field_simp
      ring
  have hz : F a = 0 := by
    simp only [F,low,intervalIntegral.integral_same,mul_zero,sub_zero,high,
      sub_self,zero_div,exp_zero]
    field_simp
    ring
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hax,
    intervalIntegral.integral_eq_sub_of_hasDerivAt h ((low_continuous a).intervalIntegrable _ _),
    hz,sub_zero]

theorem split {f : ℝ → ℝ} (hi : ∀ l r : ℝ, l ≤ r → IntegrableOn f (Ioo l r))
    {l t r : ℝ} (hlt : l ≤ t) (htr : t ≤ r) :
    (∫ u in Ioo l r, f u) = (∫ u in Ioo l t, f u) + ∫ u in Ioo t r, f u := by
  have h := intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hlt).mpr (hi _ _ hlt))
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le htr).mpr (hi _ _ htr))
  rw [intervalIntegral.integral_of_le hlt,intervalIntegral.integral_of_le htr,
    intervalIntegral.integral_of_le (hlt.trans htr)] at h
  simpa only [integral_Ioc_eq_integral_Ioo] using h.symm

theorem const_int {l r : ℝ} (hl : l ≤ r) {f : ℝ → ℝ} {c : ℝ}
    (h : ∀ u ∈ Ioo l r, f u = c) : (∫ u in Ioo l r, f u) = (r-l)*c := by
  rw [setIntegral_congr_fun measurableSet_Ioo (show EqOn f (fun _ => c) (Ioo l r) from h),
    setIntegral_const,smul_eq_mul,volume_real_Ioo,max_eq_left (sub_nonneg.mpr hl)]

theorem section_integrable (a x l r : ℝ) (_ : l ≤ r) :
    IntegrableOn (redrawValue a x) (Ioo l r) := by
  obtain ⟨C,hC⟩ := redrawValue_bounded a
  have hm : Measurable (redrawValue a x) :=
    (measurable_redrawValue a).comp measurable_prodMk_left
  exact IntegrableOn.of_bound measure_Ioo_lt_top hm.aestronglyMeasurable C
    (ae_of_all _ fun y => hC x y)

theorem accepted_high (ha : a ∈ Ioo (0:ℝ) 1) (hx : 0 ≤ x) (hxa : x < a)
    (hy : y ≤ 1) (hay : a ≤ y) :
    (∫ u in Ioo 0 y, redrawValue a x u) = 2 * high a y - (1-y) := by
  rw [split (section_integrable a x) ha.1.le hay,
    const_int ha.1.le (f := redrawValue a x) (c := 1)
      (fun u hu => redrawValue_one (max_lt hxa hu.2))]
  have he : EqOn (redrawValue a x) (high a) (Ioo a y) := by
    intro u hu
    rw [redrawValue_sorted hx (hxa.trans hu.1).le (hu.2.le.trans hy) hu.1.le,
      ite_eq_left hxa]
  rw [setIntegral_congr_fun measurableSet_Ioo he,high_integral hay]
  ring

private theorem accepted_low (ha : a ∈ Ioo (0:ℝ) 1) (hax : a ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 1) :
    (∫ u in Ioo 0 y, redrawValue a x u) = (1+y)*low a x := by
  have hx := ha.1.le.trans hax
  have hx1 := hxy.trans hy
  have h₁ (u) (hu : u ∈ Ioo 0 a) : redrawValue a x u = high a x := by
    rw [redrawValue_comm,redrawValue_sorted hu.1.le (hu.2.le.trans hax) hx1 hax,
      ite_eq_left hu.2]
  have h₂ : EqOn (redrawValue a x) (low a) (Ioo a x) := by
    intro u hu
    rw [redrawValue_comm,redrawValue_sorted (ha.1.trans hu.1).le hu.2.le hx1 hax,
      ite_eq_right hu.1.not_gt]
  have h₃ (u) (hu : u ∈ Ioo x y) : redrawValue a x u = low a x := by
    rw [redrawValue_sorted hx hu.1.le (hu.2.le.trans hy) (hax.trans hu.1.le),
      ite_eq_right hax.not_gt]
  rw [split (section_integrable a x) hx hxy,split (section_integrable a x) ha.1.le hax,
    const_int ha.1.le h₁,setIntegral_congr_fun measurableSet_Ioo h₂,
    low_integral ha.1 hax,const_int hxy h₃]
  ring

end Redraw
open Redraw

theorem redrawValue_bellman {a x y : ℝ} (ha : a ∈ Ioo 0 1) (hx : 0 ≤ x)
    (hxy : x ≤ y) (hy : y ≤ 1) (hay : a ≤ y) :
    2 * redrawValue a x y = ∫ u in Ioo (0:ℝ) 1, redrawValue a x (if u < y then u else x) := by
  let f := fun u => redrawValue a x (if u < y then u else x)
  have hi (l r : ℝ) (_ : l ≤ r) : IntegrableOn f (Ioo l r) := by
    obtain ⟨C,hC⟩ := redrawValue_bounded a
    have hm : Measurable f := ((measurable_redrawValue a).comp measurable_prodMk_left).comp
      (Measurable.ite (measurableSet_lt measurable_id measurable_const)
        measurable_id measurable_const)
    exact IntegrableOn.of_bound measure_Ioo_lt_top hm.aestronglyMeasurable C
      (ae_of_all _ fun u => hC x _)
  have h₁ : EqOn f (redrawValue a x) (Ioo 0 y) :=
    fun u hu => by simp [f,hu.2]
  have h₂ (u) (hu : u ∈ Ioo y 1) : f u = redrawValue a x x :=
    by simp [f,hu.1.not_gt]
  rw [Redraw.split hi (hx.trans hxy) hy,setIntegral_congr_fun measurableSet_Ioo h₁,
    const_int hy h₂,redrawValue_sorted hx hxy hy hay]
  split
  · rename_i hxa
    rw [accepted_high ha hx hxa hy hay,redrawValue_one (max_lt hxa hxa)]
    ring
  · rename_i hax
    rw [accepted_low ha (le_of_not_gt hax) hxy hy,
      redrawValue_sorted hx le_rfl (hxy.trans hy) (le_of_not_gt hax),ite_eq_right hax]
    ring

end ParticleReview
