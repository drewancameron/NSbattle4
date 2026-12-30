module

public import ParticlePoolExact
public import ParticlePoolEnvelope

/-! # A pointwise envelope for variation of exact sections

For two cuts inside a deterministic interval, the outer section's
probability of the whole strip controls the change, even at boundary
seeds. The envelope is fixed before the two interior cuts are chosen.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace ParticleReview.Pool

variable {X W : Type} [MeasurableSpace X] [MeasurableSpace W]
  {z f : X → ℝ} {a b u v : ℝ}

section
variable (μ : Measure X) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private theorem mass_eq_real (hz : Measurable z) (a : ℝ) :
    mass μ z a = μ.real {y | z y < a} :=
  integral_indicator_one (measurableSet_lt hz measurable_const)

private theorem mass_le_mass (hz : Measurable z) (hab : a ≤ b) :
    mass μ z a ≤ mass μ z b := by
  rw [mass_eq_real μ hz, mass_eq_real μ hz]
  exact measureReal_mono fun _ h => lt_of_lt_of_le h hab

private theorem strip_mass_eq (hz : Measurable z) (hab : a ≤ b) :
    (∫ y, strip z a b y ∂μ) = mass μ z b - mass μ z a := by
  have hs : MeasurableSet {x | z x < a} := measurableSet_lt hz measurable_const
  have ht : MeasurableSet {x | z x < b} := measurableSet_lt hz measurable_const
  rw [mass_eq_real μ hz, mass_eq_real μ hz,
    ← measureReal_sdiff (s₁ := {x | z x < b}) (s₂ := {x | z x < a})
      (fun _ h => lt_of_lt_of_le h hab) hs, ← integral_indicator_one (ht.diff hs)]
  simp [strip, indicator, and_comm]

omit [IsProbabilityMeasure μ] in
private theorem strip_mean_nonneg (z : X → ℝ) (a b : ℝ) (x : X) :
    0 ≤ sectionMean μ z b (strip z a b) x := by
  have hs (y) : 0 ≤ strip z a b y := by unfold strip; split <;> simp
  unfold sectionMean
  split
  · exact hs x
  · exact div_nonneg (integral_nonneg fun y => by split <;> simp [hs])
      (integral_nonneg fun y => by split <;> simp)

/-- The old section contributes its mass times its mean. On a null
section this contribution vanishes whatever the seed fallback. -/
private theorem weighted_mean (hz : Measurable z) (hb : ∀ x, |f x| ≤ 1) (a : ℝ) (x : X) :
    mass μ z a * sectionMean μ z a f x = ∫ y, if z y < a then f y else 0 ∂μ := by
  unfold sectionMean
  split
  next h =>
    rw [h, zero_mul]
    change 0 = ∫ y, {y | z y < a}.indicator f y ∂μ
    rw [integral_indicator (measurableSet_lt hz measurable_const)]
    have hi := norm_setIntegral_le_of_norm_le_const (μ := μ) (f := f)
      (s := {y | z y < a}) (measure_lt_top _ _) (C := 1) (fun y _ => hb y)
    rw [← mass_eq_real μ hz, h, mul_zero, norm_le_zero_iff] at hi
    exact hi.symm
  next h => exact mul_div_cancel₀ _ h

private theorem weighted_change (hz : Measurable z) (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 1) (huv : u ≤ v) (x : X) :
    mass μ z v * |sectionMean μ z v f x - sectionMean μ z u f x| ≤
      2 * (mass μ z v - mass μ z u) := by
  have hi : Integrable f μ := .of_bound hf.aestronglyMeasurable 1 (ae_of_all _ hb)
  have hj (t : ℝ) : Integrable (fun y => if z y < t then f y else 0) μ :=
    hi.indicator (measurableSet_lt hz measurable_const)
  have hs : Integrable (strip z u v) μ := .of_bound
    (measurable_strip hz u v).aestronglyMeasurable 1 (ae_of_all _ (abs_strip_le z u v))
  have he : |mass μ z v * sectionMean μ z v f x - mass μ z u * sectionMean μ z u f x| ≤
      mass μ z v - mass μ z u := by
    rw [weighted_mean μ hz hb, weighted_mean μ hz hb, ← integral_sub (hj v) (hj u),
      ← strip_mass_eq μ hz huv, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hs (ae_of_all _ fun y => ?_)
    by_cases hy : z y < u
    · simp [strip,hy,hy.trans_le huv,not_le.mpr hy]
    · by_cases hy' : z y < v <;> simp [strip,hy,hy',not_lt.mp hy,hb]
  have hp : 0 ≤ mass μ z v := by rw [mass_eq_real μ hz]; exact measureReal_nonneg
  have hd := sub_nonneg.mpr (mass_le_mass μ hz huv)
  calc
    _ = |(mass μ z v * sectionMean μ z v f x - mass μ z u * sectionMean μ z u f x) -
        (mass μ z v - mass μ z u) * sectionMean μ z u f x| := by
      rw [← abs_of_nonneg hp, ← abs_mul, abs_of_nonneg hp]
      congr 1
      ring
    _ ≤ _ := by
      rw [two_mul]
      refine (abs_sub _ _).trans (add_le_add he ?_)
      rw [abs_mul, abs_of_nonneg hd]
      exact mul_le_of_le_one_right hd (abs_sectionMean_le μ hz hb u x)

theorem sectionMean_strip_le (hz : Measurable z) (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 1) (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) (x : X) :
    |sectionMean μ z v f x - sectionMean μ z u f x| ≤
      2 * sectionMean μ z b (strip z a b) x := by
  have hp : 0 ≤ mass μ z u := by rw [mass_eq_real μ hz]; exact measureReal_nonneg
  have huv' := mass_le_mass μ hz huv
  rcases (hp.trans huv').eq_or_lt with hv|hv
  · have hu := le_antisymm (huv'.trans hv.ge) hp
    rw [show sectionMean μ z v f x = f x by simp [sectionMean, ← hv],
        show sectionMean μ z u f x = f x by simp [sectionMean, hu], sub_self, abs_zero]
    exact mul_nonneg (by norm_num) (strip_mean_nonneg μ z a b x)
  have hvb' := mass_le_mass μ hz hvb
  have hpos := hv.trans_le hvb'
  have he (y) : (if z y < b then strip z a b y else 0) = strip z a b y := by
    by_cases hy : z y < b <;> simp [hy,strip]
  conv_rhs => rhs; unfold sectionMean; rw [ite_eq_right hpos.ne']
  simp_rw [he]
  rw [strip_mass_eq μ hz (hau.trans (huv.trans hvb)), sub_div, div_self hpos.ne']
  have hr := div_le_div₀ hp (mass_le_mass μ hz hau) hv hvb'
  have hc := (le_div_iff₀' hv).mpr (weighted_change μ hz hf hb huv x)
  rw [mul_div_assoc, sub_div, div_self hv.ne'] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hr _) (by norm_num))

end

variable (D : Kernel X W) (Q : Kernel W X) [IsMarkovKernel D] [IsMarkovKernel Q]

theorem sectionStep_strip_mem (hz : Measurable z) (a b : ℝ) (x : X) :
    sectionStep D Q z b (strip z a b) x ∈ Icc (0:ℝ) 1 :=
  ⟨integral_nonneg fun w => strip_mean_nonneg (Q w) z a b x,
    (le_abs_self _).trans (abs_expect_le (D x) fun w =>
      abs_sectionMean_le (Q w) hz (abs_strip_le z a b) b x)⟩

/-- A common pointwise envelope for all pairs of nested cuts in the interval. -/
theorem sectionStep_strip_le (hz : Measurable z) (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 1) (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) (x : X) :
    |sectionStep D Q z v f x - sectionStep D Q z u f x| ≤
      2 * sectionStep D Q z b (strip z a b) x := by
  have hi {g : X → ℝ} (hg : Measurable g) (hc : ∀ y, |g y| ≤ 1) (t : ℝ) :
      Integrable (fun w => sectionMean (Q w) z t g x) (D x) :=
    .of_bound ((measurable_sectionMean Q hz hg t).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
        (ae_of_all _ fun w => abs_sectionMean_le (Q w) hz hc t x)
  unfold sectionStep
  rw [← integral_sub (hi hf hb v) (hi hf hb u), ← integral_const_mul, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le
    ((hi (measurable_strip hz a b) (abs_strip_le z a b) b).const_mul _)
    (ae_of_all _ fun w => sectionMean_strip_le (Q w) hz hf hb hau huv hvb x)

variable {π : Measure X} {ν : Measure W} [IsProbabilityMeasure π] [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]

theorem sectionStep_strip_integral (h : (π ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q)
    (hz : Measurable z) (hu : π.map z = NestedSampling.unitDraw) (hab : a ≤ b) :
    (∫ x in {x | z x < b}, sectionStep D Q z b (strip z a b) x ∂π) ≤ b - a := by
  rw [sectionStep_invariant h hz (measurable_strip hz a b) (abs_strip_le z a b),
    ← integral_indicator (measurableSet_lt hz measurable_const)]
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (strip_uniform hz hu hab)
  filter_upwards with x
  by_cases hx : z x < b <;> simp [indicator,strip,hx]

end ParticleReview.Pool
