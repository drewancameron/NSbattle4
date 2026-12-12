module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! # Scalar parameter integrals in the row L² norm (G2T.57–58) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Function
open scoped ENNReal

namespace NestedSampling
variable {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]

/-- The real `lpNorm` at exponent two, for the chosen measurable representative. -/
theorem lpNorm_two_sq_eq_integral_sq (μ : Measure Ω) {f : Ω → ℝ} (hf : Measurable f) :
    (lpNorm f 2 μ)^2 = ∫ ω, (f ω)^2 ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf.aestronglyMeasurable]
  norm_num [← Real.sqrt_eq_rpow, ← one_div,Real.norm_eq_abs,Real.sq_sqrt (integral_nonneg fun ω => sq_nonneg (f ω))]

/-- The section norms are Borel for an everywhere jointly measurable real family. -/
theorem measurable_lpNorm_two_section (μ : Measure Ω) [SFinite μ] (F : A → Ω → ℝ)
    (hm : Measurable (uncurry F)) : Measurable (fun a => lpNorm (F a) 2 μ) := by
  have h (a) : (∫ ω, (F a ω)^2 ∂μ) = (lpNorm (F a) 2 μ)^2 :=
    (lpNorm_two_sq_eq_integral_sq μ (hm.comp (measurable_const.prodMk measurable_id))).symm
  have hI := (((hm.pow_const 2).stronglyMeasurable).integral_prod_right' (ν := μ)).measurable
  convert Real.continuous_sqrt.measurable.comp hI using 1
  funext a
  change _ = Real.sqrt (∫ ω, (F a ω)^2 ∂μ)
  rw [h,Real.sqrt_sq lpNorm_nonneg]

/-- On finite measures, a bounded jointly measurable family has integrable section norms. -/
theorem integrable_lpNorm_two_section (ν : Measure A) (μ : Measure Ω)
    [IsFiniteMeasure ν] [IsFiniteMeasure μ] (F : A → Ω → ℝ) (hm : Measurable (uncurry F))
    {B : ℝ} (hb : ∀ a ω, |F a ω| ≤ B) : Integrable (fun a => lpNorm (F a) 2 μ) ν := by
  apply Integrable.of_bound (measurable_lpNorm_two_section μ F hm).aestronglyMeasurable
    (lpNorm (fun _ : Ω => B) 2 μ)
  exact ae_of_all _ fun a => (Real.norm_of_nonneg lpNorm_nonneg).trans_le
    (lpNorm_mono_real (memLp_const B) (hb a))

private theorem integral_mul_le_lpNorm_two {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ ω, f ω * g ω ∂μ) ≤ lpNorm f 2 μ * lpNorm g 2 μ := by
  have h := integral_mul_norm_le_Lp_mul_Lq (p := (2:ℝ)) (q := (2:ℝ))
    (by norm_num [Real.holderConjugate_iff]) (by simpa using hf) (by simpa using hg)
  apply (integral_mono (hf.integrable_mul hg) (hf.norm.integrable_mul hg.norm)
    (fun ω => (le_abs_self _).trans_eq (abs_mul _ _))).trans
  simpa [lpNorm_eq_integral_norm_rpow_toReal (p := 2) (by norm_num) (by simp) hf.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (p := 2) (by norm_num) (by simp) hg.aestronglyMeasurable,one_div] using h

/-- Integral Minkowski inequality for a bounded jointly measurable real family on
finite measures. The left side uses the pointwise scalar parameter integral. -/
theorem lpNorm_integral_le_integral_lpNorm (ν : Measure A) (μ : Measure Ω)
    [IsFiniteMeasure ν] [IsFiniteMeasure μ] (F : A → Ω → ℝ) (hm : Measurable (uncurry F))
    {B : ℝ} (hb : ∀ a ω, |F a ω| ≤ B) :
    lpNorm (fun ω => ∫ a, F a ω ∂ν) 2 μ ≤ ∫ a, lpNorm (F a) 2 μ ∂ν := by
  let G (ω) := ∫ a, F a ω ∂ν
  have hmG : Measurable G := (hm.stronglyMeasurable.integral_prod_left (μ := ν)).measurable
  have hbG (ω) : |G ω| ≤ B * ν.real univ := by
    simpa only [G,Real.norm_eq_abs] using norm_integral_le_of_norm_le_const
      (μ := ν) (f := fun a => F a ω) (ae_of_all _ fun a => hb a ω)
  have hG : MemLp G 2 μ := .of_bound hmG.aestronglyMeasurable _ (ae_of_all _ hbG)
  have hF (a) : MemLp (F a) 2 μ := .of_bound
    (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable B (ae_of_all _ (hb a))
  have hP : Integrable (uncurry fun a ω => F a ω * G ω) (ν.prod μ) := by
    apply Integrable.of_bound (hm.mul (hmG.comp measurable_snd)).aestronglyMeasurable (B * (B * ν.real univ))
    apply ae_of_all
    rintro ⟨a,ω⟩
    change |F a ω * G ω| ≤ _
    rw [abs_mul]
    exact mul_le_mul (hb a ω) (hbG ω) (abs_nonneg _) ((abs_nonneg _).trans (hb a ω))
  have hM := integrable_lpNorm_two_section ν μ F hm hb
  have hineq : (lpNorm G 2 μ)^2 ≤ (∫ a, lpNorm (F a) 2 μ ∂ν) * lpNorm G 2 μ := calc
    _ = ∫ ω, (G ω)^2 ∂μ := lpNorm_two_sq_eq_integral_sq μ hmG
    _ = ∫ ω, ∫ a, F a ω * G ω ∂ν ∂μ := by simp [G,integral_mul_const,sq]
    _ = ∫ a, ∫ ω, F a ω * G ω ∂μ ∂ν := (integral_integral_swap hP).symm
    _ ≤ ∫ a, lpNorm (F a) 2 μ * lpNorm G 2 μ ∂ν :=
      integral_mono hP.integral_prod_left (hM.mul_const _) fun a => integral_mul_le_lpNorm_two (hF a) hG
    _ = _ := integral_mul_const _ _
  change lpNorm G 2 μ ≤ _
  rcases eq_or_lt_of_le (lpNorm_nonneg (f := G) (p := 2) (μ := μ)) with h | h
  · rw [← h]; exact integral_nonneg fun _ => lpNorm_nonneg
  · apply (mul_le_mul_iff_left₀ h).mp
    simpa only [sq,mul_comm] using hineq

/-- Minkowski on a finite measurable parameter set, assuming joint measurability
and the uniform envelope only on the subtype. -/
theorem lpNorm_setIntegral_le_setIntegral_lpNorm (ν : Measure A) (μ : Measure Ω)
    [IsFiniteMeasure μ] {s : Set A} (hs : MeasurableSet s) (hfin : ν s < ∞)
    (F : A → Ω → ℝ) (hm : Measurable (fun p : s × Ω => F p.1.val p.2))
    {B : ℝ} (hb : ∀ a ∈ s, ∀ ω, |F a ω| ≤ B) :
    lpNorm (fun ω => ∫ a in s, F a ω ∂ν) 2 μ ≤ ∫ a in s, lpNorm (F a) 2 μ ∂ν := by
  let ρ := ν.comap (Subtype.val : s → A)
  have : IsFiniteMeasure ρ := ⟨by simpa [ρ,comap_subtype_coe_apply hs] using hfin⟩
  have h := lpNorm_integral_le_integral_lpNorm ρ μ (fun a : s => F a.val) hm (fun a => hb a.val a.property)
  have hleft (ω) := integral_subtype_comap (μ := ν) hs (fun a => F a ω)
  have hright := integral_subtype_comap (μ := ν) hs (fun a => lpNorm (F a) 2 μ)
  simpa only [ρ,hleft,hright] using h

/-- On a finite measurable parameter set the row L² norms of the sections
are integrable, using only the bounded measurable representative on that set. -/
theorem integrableOn_lpNorm_two_section (ν : Measure A) (μ : Measure Ω)
    [IsFiniteMeasure μ] {s : Set A} (hs : MeasurableSet s) (hfin : ν s < ∞)
    (F : A → Ω → ℝ) (hm : Measurable (fun p : s × Ω => F p.1.val p.2))
    {B : ℝ} (hb : ∀ a ∈ s, ∀ ω, |F a ω| ≤ B) :
    IntegrableOn (fun a => lpNorm (F a) 2 μ) s ν := by
  let ρ := ν.comap (Subtype.val : s → A)
  have : IsFiniteMeasure ρ := ⟨by simpa [ρ,comap_subtype_coe_apply hs] using hfin⟩
  exact (integrableOn_iff_comap_subtypeVal hs).mpr
    (integrable_lpNorm_two_section ρ μ (fun a : s => F a.val) hm (fun a => hb a.val a.property))

end NestedSampling
