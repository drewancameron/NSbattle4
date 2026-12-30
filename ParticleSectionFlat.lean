module

public import ParticleSectionFluid
public import ParticleSectionGrid
import all ParticleSectionFluid

/-! # Quadratic error of the constant-density approximation

Below the current radius the reference density is exactly N/r. Once
the cut a exceeds the radius, its relative excess a/r - 1 grows by
at least 1/N per event. The growth in N times its square pays for the
missing strip in that event's inflow.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
namespace ParticleReview.Growing
open Pool

variable {X W : Type} [MeasurableSpace X] [MeasurableSpace W]
    {π : Measure X} [IsProbabilityMeasure π] {z f : X → ℝ}
    {a H : ℝ} {n j : ℕ}

private theorem density_step (n j : ℕ) (I : ℝ) :
    population n / radius n (j+1) * I =
      population n / radius n j * I + I / radius n j := by
  have hn := pop_pos n
  have hr := radius_pos n j
  rw [show radius n (j+1) = radius n j * (population n / (population n + 1)) from pow_succ _ _]
  field_simp

private theorem excess_step (ha : radius n j ≤ a) :
    population n * ((a - radius n j) / radius n j)^2 + (a - radius n j) / radius n j ≤
      population n * ((a - radius n (j+1)) / radius n (j+1))^2 := by
  let u := (a - radius n j) / radius n j
  let v := (a - radius n (j+1)) / radius n (j+1)
  have hn := pop_pos n
  have hr := radius_pos n j
  have ht := radius_pos n (j+1)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr ha) hr.le
  have he : population n * (v - u) = a / radius n j := by
    unfold u v
    rw [sub_div, sub_div, div_self hr.ne', div_self ht.ne', sub_sub_sub_cancel_right]
    have h := density_step n j a
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,mul_div_assoc,mul_div_assoc] at h
    rw [mul_sub,h,add_sub_cancel_left]
  have hv : 1 ≤ population n * (v-u) := he.symm ▸ (one_le_div hr).mpr ha
  have hdiff : 0 ≤ v-u := nonneg_of_mul_nonneg_right (zero_le_one.trans hv) hn
  calc
    _ ≤ population n * u^2 + population n * (v-u) * u :=
      add_le_add le_rfl (le_mul_of_one_le_left hu hv)
    _ = population n * (v*u) := by ring
    _ ≤ population n * v^2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sub_nonneg.mp hdiff) (hu.trans (sub_nonneg.mp hdiff))) hn.le

theorem fluid_flat_relative (hz : Measurable z) (hu : π.map z = unitDraw)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (ha : a ∈ Icc (0:ℝ) 1) (n j : ℕ) :
    |fluid π z n j (fun x => if z x < a then f x else 0) -
      population n / radius n j * (∫ x in {x | z x < a}, f x ∂π)| ≤
      population n * ((a - radius n j) / radius n j)^2 := by
  have hn := pop_pos n
  induction j with
  | zero =>
    rw [fluid_below hz n 0 f (by simpa [radius] using ha.2),sub_self,abs_zero]
    positivity
  | succ j ih =>
    rw [fluid_succ, density_step, inflow_cut hz, add_sub_add_comm]
    rcases le_total a (radius n j) with h|h
    · rw [fluid_below hz n j f h,min_eq_left h,sub_self,sub_self,zero_add,abs_zero]
      positivity
    rw [min_eq_right h]
    refine (abs_add_le _ _).trans ((add_le_add ih ?_).trans (excess_step h))
    rw [abs_sub_comm, ← sub_div,abs_div,abs_of_pos (radius_pos n j)]
    exact div_le_div_of_nonneg_right
      (cut_change hz hu ⟨(radius_pos n j).le, radius_le_one n j⟩ ha h hf hb) (radius_pos n j).le

theorem fluid_flat (hz : Measurable z) (hu : π.map z = unitDraw)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (ha : a ∈ Icc (0:ℝ) 1)
    (hj : j / population n ≤ H) :
    |fluid π z n j (fun x => if z x < a then f x else 0) -
      population n / radius n j * (∫ x in {x | z x < a}, f x ∂π)| ≤
      population n * Real.exp (2 * H) * |a - radius n j| ^ 2 := by
  have hi := (inv_radius_le_exp n j).trans (Real.exp_le_exp.mpr hj)
  have hr := radius_pos n j
  refine (fluid_flat_relative hz hu hf hb ha n j).trans ?_
  rw [div_eq_mul_inv,mul_pow,mul_comm ((_ - _) ^ 2),← mul_assoc,sq_abs,
    two_mul H,Real.exp_add,← sq (Real.exp H)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hi 2) (pop_pos n).le)
    (sq_nonneg _)

variable {ν : Measure W} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]

/-- The leading term for a masked section move uses the original mark
integral on the same strict cut, by exact section invariance. -/
theorem fluid_maskedStep_flat (h : (π ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q)
    (hz : Measurable z) (hu : π.map z = unitDraw)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (ha : a ∈ Icc (0:ℝ) 1)
    (hj : j / population n ≤ H) :
    |fluid π z n j (maskedStep D Q z a f) -
      population n / radius n j * (∫ x in {x | z x < a}, f x ∂π)| ≤
      population n * Real.exp (2 * H) * |a - radius n j| ^ 2 := by
  have hc (x) : |sectionStep D Q z a f x| ≤ 1 :=
    abs_expect_le (D x) fun w => abs_sectionMean_le (Q w) hz hb a x
  have he := fluid_flat hz hu (measurable_sectionStep D Q hz hf a) hc ha hj
  rw [sectionStep_invariant h hz hf hb] at he
  exact he

end ParticleReview.Growing
