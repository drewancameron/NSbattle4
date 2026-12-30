module

public import ParticleSectionMax
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # Strong maximal inequality on the sections

Integrate the weak inequality at threshold t^(q-1). Young's inequality
then gives the conjugate exponent q as operator bound. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
namespace ParticleReview.Pool

variable {p q : ℝ}

private theorem layer_bound (h : p.HolderConjugate q) {u v B : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : v ≤ B) :
    v ^ p + p * q * (∫ t in Ioo 0 (B ^ (p-1)),
      if t ^ (q-1) < v then u - t ^ (q-1) else 0) ≤ q ^ p * u ^ p := by
  have hm : (q-1)*(p-1) = 1 := by linear_combination h.mul_eq_add
  have hv' := rpow_nonneg hv (p-1)
  have he : (∫ t in Ioo 0 (B ^ (p-1)), if t ^ (q-1) < v then u - t ^ (q-1) else 0) =
      ∫ t in Ioo 0 (v ^ (p-1)), u - t ^ (q-1) := by
    have hs : Ioo 0 (B ^ (p-1)) ∩ {t : ℝ | t ^ (q-1) < v} = Ioo 0 (v ^ (p-1)) := by
      have ht (t : ℝ) (ht : 0 < t) : t ^ (q-1) < v ↔ t < v ^ (p-1) := by
        rw [← rpow_lt_rpow_iff (rpow_nonneg ht.le (q-1)) hv h.sub_one_pos,
          ← rpow_mul ht.le,hm,rpow_one]
      ext t
      exact ⟨fun ⟨⟨a,_⟩,b⟩ => ⟨a,(ht t a).mp b⟩,fun ⟨a,b⟩ =>
        ⟨⟨a,b.trans_le (rpow_le_rpow hv hb h.sub_one_pos.le)⟩,(ht t a).mpr b⟩⟩
    rw [← hs, ← setIntegral_indicator (t := {t : ℝ | t ^ (q-1) < v}) (measurableSet_lt
      (measurable_id.pow_const (q-1)) measurable_const)]
    rfl
  have hy := young_inequality_of_nonneg (mul_nonneg h.symm.pos.le hu) hv' h
  rw [mul_rpow h.symm.pos.le hu, ← rpow_mul hv,h.sub_one_mul_conj] at hy
  have hi : IntegrableOn (fun t : ℝ => t ^ (q-1)) (Ioo 0 (v ^ (p-1))) :=
    ((continuous_id.rpow_const fun _ => Or.inr h.symm.sub_one_pos.le).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  rw [he, integral_sub (integrable_const _) hi,setIntegral_const, smul_eq_mul,
    volume_real_Ioo_of_le hv', sub_zero, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hv',integral_rpow (.inl (by linarith [h.symm.lt])),
    sub_add_cancel,Real.zero_rpow h.symm.ne_zero,sub_zero, ← rpow_mul hv,h.sub_one_mul_conj]
  have hh := mul_le_mul_of_nonneg_left hy h.pos.le
  rw [mul_add, mul_div_cancel₀ _ h.ne_zero, ← mul_div_assoc,← div_mul_eq_mul_div,h.div_conj_eq_sub_one] at hh
  rw [mul_sub,mul_assoc p q (v ^ p / q),mul_div_cancel₀ _ h.symm.ne_zero]
  linear_combination hh

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {z f : X → ℝ} {B : ℝ}

/-- Maximal inequality with the Doob constant, uniform in the rank law. -/
theorem sectionMax_lp (h : p.HolderConjugate q) (hz : Measurable z) (hf : Measurable f)
    (h0 : 0 ≤ f) (hb : ∀ x, |f x| ≤ B) :
    (∫ x, sectionMax μ z f x ^ p ∂μ) ≤ q ^ p * ∫ x, f x ^ p ∂μ := by
  let M := sectionMax μ z f
  have hM : Measurable M := sectionMax_measurable μ hz hf
  have hp (x) : 0 ≤ M x := (h0 x).trans (le_sectionMax _ _ _ _)
  have hu (x) : M x ≤ B := sectionMax_le μ hz hb x
  let ν := volume.restrict (Ioo 0 (B^(p-1)))
  let g (x : X) (t : ℝ) := if t ^ (q-1) < M x then f x - t ^ (q-1) else 0
  have hg : Measurable (Function.uncurry g) := by
    unfold Function.uncurry g M
    exact Measurable.ite (measurableSet_lt (measurable_snd.pow_const _)
      (hM.comp measurable_fst)) ((hf.comp measurable_fst).sub (measurable_snd.pow_const _))
      measurable_const
  have hi : Integrable (Function.uncurry g) (μ.prod ν) := by
    have : IsFiniteMeasure ν := by unfold ν; infer_instance
    refine .of_bound hg.aestronglyMeasurable (B+B) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := B^(p-1))))] with y hy
    rw [Real.norm_eq_abs]
    unfold Function.uncurry g
    split
    next hlt =>
      exact (abs_sub _ _).trans (add_le_add (hb _) (by
        rw [abs_of_nonneg (rpow_nonneg hy.1.le _)]; exact hlt.le.trans (hu _)))
    next =>
      have := (hp y.1).trans (hu _)
      simp [this]
  have hpos : 0 ≤ ∫ x, ∫ t, g x t ∂ν ∂μ := by
    rw [integral_integral_swap hi]
    refine integral_nonneg fun t => ?_
    have hw := sectionMax_weak μ hz hf hb (t^(q-1))
    rw [← integral_indicator (measurableSet_lt measurable_const hM)] at hw
    exact hw
  have ir {u : X → ℝ} (hm : Measurable u) (hn : 0 ≤ u) (hb' : ∀ x, u x ≤ B) :
      Integrable (fun x => u x ^ p) μ := by
    refine .of_bound (hm.pow_const p).aestronglyMeasurable (B^p) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg (hn x) p)]
    exact rpow_le_rpow (hn x) (hb' x) h.pos.le
  have iu := ir hf h0 (fun x => (le_abs_self _).trans (hb x))
  have iv := ir hM hp hu
  have ig : Integrable (fun x => p*q*(∫ t, g x t ∂ν)) μ := hi.integral_prod_left.const_mul _
  have hl := integral_mono (iv.add ig) (iu.const_mul (q^p)) (fun x =>
    layer_bound h (h0 x) (hp x) (hu x))
  simp only [Pi.add_apply] at hl
  rw [integral_add iv ig,integral_const_mul,integral_const_mul] at hl
  exact (le_add_of_nonneg_right (mul_nonneg (mul_nonneg h.pos.le h.symm.pos.le) hpos)).trans hl

end ParticleReview.Pool
