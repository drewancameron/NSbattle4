module

public import ParticleTimeTrapDefs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! # Normalizability and second moments of the ridge prior

Integrating first in the thin coordinate cancels the large height
and leaves a Gaussian in the first coordinate. The second coordinate
is no larger in absolute value than its rescaled Gaussian variable.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real NestedSampling
namespace ParticleReview.Shrinking

/-- Use ordinary product coordinates for the two-dimensional model. -/
def trapCoordinates : (ℝ × ℝ) ≃ᵐ Point 2 :=
  MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 _)

theorem trapCoordinates_preserving : MeasurePreserving trapCoordinates volume volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

@[simp] theorem trapCoordinates_fst (z : ℝ × ℝ) : trapCoordinates z 0 = z.1 := rfl

@[simp] theorem trapCoordinates_snd (z : ℝ × ℝ) : trapCoordinates z 1 = z.2 := rfl

private theorem trap_gauss :
    Integrable (fun t : ℝ => exp (-(t^2))) volume := by
  simpa using integrable_exp_neg_mul_sq (b := 1) one_pos

private theorem trap_gauss_sq :
    Integrable (fun t : ℝ => t^2 * exp (-(t^2))) volume := by
  simpa [Real.rpow_two] using integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos
    (by norm_num : (-1:ℝ) < 2)

private theorem trap_product {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hi : Integrable (fun t => f t * exp (-(t^2))) volume) (hj : Integrable g volume) :
    Integrable (fun z : ℝ × ℝ =>
      f z.1 * trapHeight z.1 * g (exp (z.1^2) * trapHeight z.1 * z.2)) volume := by
  let s := fun t : ℝ => exp (t^2) * trapHeight t
  have hs (t) : 0 < s t := mul_pos (exp_pos _) (trapHeight_pos _)
  have hF : Continuous (fun z : ℝ × ℝ => f z.1 * trapHeight z.1 * g (s z.1 * z.2)) := by
    unfold s trapHeight
    fun_prop
  refine (integrable_prod_iff hF.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · exact ae_of_all _ fun t => (hj.comp_mul_left' (hs t).ne').const_mul (f t * trapHeight t)
  refine (hi.norm.mul_const (∫ y : ℝ, ‖g y‖)).congr (ae_of_all _ fun t => ?_)
  change ‖f t * exp (-(t^2))‖ * (∫ y : ℝ, ‖g y‖) =
    ∫ y : ℝ, ‖f t * trapHeight t * g (s t * y)‖
  simp_rw [norm_mul]
  rw [integral_const_mul,Measure.integral_comp_mul_left (fun w => ‖g w‖),
    abs_of_pos (inv_pos.mpr (hs t)),smul_eq_mul,Real.norm_of_nonneg (exp_pos _).le,
    Real.norm_of_nonneg (trapHeight_pos _).le,exp_neg]
  have hp := trapHeight_pos t
  unfold s
  field_simp

theorem trapDensity_integrable : Integrable trapDensity volume := by
  rw [← trapCoordinates_preserving.integrable_comp_emb trapCoordinates.measurableEmbedding]
  simpa only [Function.comp_def,trapDensity,trapCoordinates_fst,trapCoordinates_snd,one_mul] using
    trap_product (f := fun _ => 1) (g := fun y => exp (-(y^2)))
      continuous_const (by fun_prop) (by simpa using trap_gauss) trap_gauss

theorem trapDensity_moment :
    Integrable (fun x => ‖x‖^2 * trapDensity x) volume := by
  rw [← trapCoordinates_preserving.integrable_comp_emb trapCoordinates.measurableEmbedding]
  have h₁ := trap_product (f := fun t => t^2) (g := fun y => exp (-(y^2)))
    (by fun_prop) (by fun_prop) trap_gauss_sq trap_gauss
  have h₂ := trap_product (f := fun _ => 1) (g := fun y => y^2 * exp (-(y^2)))
    continuous_const (by fun_prop) (by simpa using trap_gauss) trap_gauss_sq
  have hm : Measurable (fun x => ‖x‖^2 * trapDensity x) := by
    unfold trapDensity trapHeight
    fun_prop
  refine (h₁.add h₂).mono' (hm.comp trapCoordinates.measurable).aestronglyMeasurable ?_
  refine ae_of_all _ fun z => ?_
  have hs : 1 ≤ exp (z.1^2) * trapHeight z.1 :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp (sq_nonneg _))
      (Real.one_le_exp (by positivity))
  have hb : z.2^2 ≤ (exp (z.1^2) * trapHeight z.1 * z.2)^2 := by
    rw [mul_pow]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hs)
  rw [Function.comp_apply,Real.norm_of_nonneg
    (mul_nonneg (sq_nonneg ‖trapCoordinates z‖) (trapDensity_pos _).le)]
  simp only [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Real.norm_eq_abs,sq_abs,
    Pi.add_apply,trapDensity,trapCoordinates_fst,trapCoordinates_snd,one_mul]
  have hp := trapHeight_pos z.1
  calc
    _ ≤ (z.1^2 + (exp (z.1^2)*trapHeight z.1*z.2)^2) *
        (trapHeight z.1 * exp (-((exp (z.1^2)*trapHeight z.1*z.2)^2))) :=
      mul_le_mul_of_nonneg_right (add_le_add le_rfl hb) (by positivity)
    _ = _ := by ring

end ParticleReview.Shrinking
