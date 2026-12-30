module

public import ParticlePoolConditional
public import ParticlePoolWeight
import Mathlib.Algebra.Field.GeomSum

/-! # Approximation of the exact conditional section

The bias given a section is the seed coefficient times a centred mark.
Integration over strict seeds supplies a factor of the section mass, so
the resulting bound is uniform even for arbitrarily small sections.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace ParticleReview.Pool

theorem hold_mass_le (m : ℕ) {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) :
    q * hold m q ≤ 1 / ((m:ℝ) + 1) := by
  unfold hold
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by
    linarith [mul_geom_sum (1-q) (m+1), pow_nonneg (sub_nonneg.mpr hq.2) (m+1)]) (by positivity)

variable {X W : Type} [MeasurableSpace X] [MeasurableSpace W]
    (μ : Measure X) [IsProbabilityMeasure μ] (m : ℕ) {z f : X → ℝ} {B : ℝ}

/-- Draw from the exact strict section, keeping the seed on a null section. -/
def sectionMean (z : X → ℝ) (a : ℝ) (f : X → ℝ) (x : X) : ℝ :=
  if mass μ z a = 0 then f x else (∫ y, if z y < a then f y else 0 ∂μ) / mass μ z a

omit [IsProbabilityMeasure μ] in
private theorem section_mass_eq (hz : Measurable z) (a : ℝ) :
    mass μ z a = μ.real {x | z x < a} :=
  integral_indicator_one (measurableSet_lt hz measurable_const)

private theorem section_mass_mem (hz : Measurable z) (a : ℝ) :
    mass μ z a ∈ Icc (0:ℝ) 1 := by
  rw [section_mass_eq μ hz a]
  exact ⟨measureReal_nonneg,measureReal_le_one⟩

private theorem section_numerator (hz : Measurable z) (hb : ∀ x, |f x| ≤ B) (a : ℝ) :
    |∫ y, if z y < a then f y else 0 ∂μ| ≤ B * mass μ z a := by
  change |∫ y, {x | z x < a}.indicator f y ∂μ| ≤ _
  rw [integral_indicator (measurableSet_lt hz measurable_const), section_mass_eq μ hz a,
    ← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) (fun x _ => by
    simpa using hb x)

theorem abs_sectionMean_le (hz : Measurable z) (hb : ∀ x, |f x| ≤ B) (a : ℝ) (x : X) :
    |sectionMean μ z a f x| ≤ B := by
  unfold sectionMean
  split
  · exact hb x
  next h =>
    have hp := lt_of_le_of_ne (section_mass_mem μ hz a).1 (Ne.symm h)
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
    exact section_numerator μ hz hb a

theorem op_bias (hz : Measurable z) (hf : Measurable f) (hb : ∀ x, |f x| ≤ B)
    (a : ℝ) (x : X) :
    op μ m z a f x - sectionMean μ z a f x =
      hold m (mass μ z a) * (f x - sectionMean μ z a f x) := by
  have he : (∫ y, if z y < a then f y else 0 ∂μ) = mass μ z a * sectionMean μ z a f x := by
    unfold sectionMean
    split
    next h =>
      have hi := section_numerator μ hz hb a
      rw [h, mul_zero, abs_nonpos_iff] at hi
      rw [h, zero_mul, hi]
    next h => exact (mul_div_cancel₀ _ h).symm
  rw [op_eq _ _ hz hf hb, he]
  linear_combination sectionMean μ z a f x * hold_add m (mass μ z a)

theorem op_bias_le (hz : Measurable z) (hf : Measurable f) (hb : ∀ x, |f x| ≤ B)
    (a : ℝ) (x : X) :
    |op μ m z a f x - sectionMean μ z a f x| ≤ 2 * B * hold m (mass μ z a) := by
  have hq := section_mass_mem μ hz a
  have hh := (pow_nonneg (sub_nonneg.mpr hq.2) m).trans (hold_bounds m hq).1
  rw [op_bias μ m hz hf hb, abs_mul, abs_of_nonneg hh, mul_comm, two_mul]
  exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans
    (add_le_add (hb x) (abs_sectionMean_le μ hz hb a x))) hh

/-- Averaging with respect to the unnormalised restriction to strict seeds
cancels the reciprocal section mass in the geometric sum estimate. -/
theorem integrated_op_bias (hz : Measurable z) (hf : Measurable f) (hb : ∀ x, |f x| ≤ B)
    (a : ℝ) :
    (∫ x in {x | z x < a}, |op μ m z a f x - sectionMean μ z a f x| ∂μ) ≤
      2 * B / ((m:ℝ) + 1) := by
  obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure μ
  have hB := (abs_nonneg _).trans (hb x)
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    (integrable_const _) (ae_of_all _ (op_bias_le μ m hz hf hb a))).trans ?_
  rw [setIntegral_const, smul_eq_mul, ← section_mass_eq μ hz a]
  convert mul_le_mul_of_nonneg_left (hold_mass_le m (section_mass_mem μ hz a))
    (show 0 ≤ 2 * B by positivity) using 1 <;> ring

variable (D : Kernel X W) (Q : Kernel W X) [IsMarkovKernel D] [IsMarkovKernel Q]

/-- First draw the auxiliary variable, then use its exact strict section. -/
def sectionStep (z : X → ℝ) (a : ℝ) (f : X → ℝ) (x : X) :=
  ∫ w, sectionMean (Q w) z a f x ∂D x

omit [IsMarkovKernel Q] in
theorem measurable_sectionMean (hz : Measurable z) (hf : Measurable f) (a : ℝ) :
    Measurable (fun t : X × W => sectionMean (Q t.2) z a f t.1) := by
  have h (g : X → ℝ) (hg : Measurable g) :
      Measurable (fun t : X × W => ∫ y, if z y < a then g y else 0 ∂Q t.2) := by
    have hm : Measurable (fun y => if z y < a then g y else 0) :=
      Measurable.ite (measurableSet_lt hz measurable_const) hg measurable_const
    exact (hm.stronglyMeasurable.integral_kernel (κ := Q)).measurable.comp measurable_snd
  have hq : Measurable (fun t : X × W => mass (Q t.2) z a) := h _ measurable_const
  exact Measurable.ite (measurableSet_eq_fun hq measurable_const) (hf.comp measurable_fst)
    ((h f hf).div hq)

omit [IsMarkovKernel Q] in
theorem measurable_sectionStep (hz : Measurable z) (hf : Measurable f) (a : ℝ) :
    Measurable (sectionStep D Q z a f) :=
  ((measurable_sectionMean Q hz hf a).stronglyMeasurable.integral_kernel_prod_right'
    (κ := D)).measurable

variable {π : Measure X} {ν : Measure W} [IsProbabilityMeasure π] [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]

/-- The same uniform bound survives mixing over sections. No positive
lower bound on any passing mass is needed. -/
theorem integrated_step_bias (h : (π ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q)
    (hz : Measurable z) (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) (a : ℝ) :
    (∫ x in {x | z x < a}, |step D Q m z a f x - sectionStep D Q z a f x| ∂π) ≤
      2 * B / ((m:ℝ) + 1) := by
  let g (t : X × W) := if z t.1 < a then
    |op (Q t.2) m z a f t.1 - sectionMean (Q t.2) z a f t.1| else 0
  have hs : MeasurableSet {x | z x < a} := measurableSet_lt hz measurable_const
  have hM := measurable_sectionMean Q hz hf a
  have hg : Measurable g := Measurable.ite
    (measurableSet_lt (hz.comp measurable_fst) measurable_const)
    (continuous_abs.measurable.comp (((measurable_conditional Q m hz hf hb).comp
      (((measurable_const (a := a)).prodMk measurable_fst).prodMk measurable_snd)).sub hM))
    measurable_const
  have hg0 (t) : 0 ≤ g t := by unfold g; split <;> simp
  have hgB (t : X × W) : |g t| ≤ B + B := by
    rw [abs_of_nonneg (hg0 t)]
    unfold g
    split
    · exact (abs_sub _ _).trans (add_le_add (abs_op_le _ _ z a hb t.1)
        (abs_sectionMean_le _ hz hb a t.1))
    · have := (abs_nonneg _).trans (hb t.1)
      positivity
  have hi : Integrable (fun x => ∫ w, g (x,w) ∂D x) π :=
    .of_bound (hg.stronglyMeasurable.integral_kernel_prod_right' (κ := D)).aestronglyMeasurable
      (B+B) (ae_of_all _ fun x => abs_expect_le (D x) (fun w => hgB (x,w)))
  rw [← integral_indicator hs]
  calc
    _ ≤ ∫ x, ∫ w, g (x,w) ∂D x ∂π := by
      refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_) hi (ae_of_all _ fun x => ?_)
      · simp only [Pi.zero_apply, Set.indicator]
        split <;> simp
      by_cases hx : z x < a
      · have hj : Integrable (fun w => sectionMean (Q w) z a f x) (D x) :=
          .of_bound (hM.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable B
            (ae_of_all _ fun w => abs_sectionMean_le _ hz hb a x)
        simp only [Set.indicator,mem_ofPred_eq,hx,↓reduceIte,g,step,sectionStep]
        rw [← integral_sub (integrable_conditional D Q m hz hf hb a x) hj]
        exact abs_integral_le_integral_abs
      · rw [Set.indicator_of_notMem (show x ∉ {x | z x < a} from hx)]
        exact integral_nonneg fun w => hg0 (x,w)
    _ = ∫ w, ∫ x, g (x,w) ∂Q w ∂ν := joint_integral h hg hgB
    _ ≤ ∫ _w, 2 * B / ((m:ℝ) + 1) ∂ν := by
      refine integral_mono_of_nonneg (ae_of_all _ fun w =>
        integral_nonneg fun x => hg0 (x,w)) (integrable_const _) (ae_of_all _ fun w => ?_)
      have he := integrated_op_bias (Q w) m hz hf hb a
      rw [← integral_indicator hs] at he
      exact he
    _ = _ := by simp

end ParticleReview.Pool
