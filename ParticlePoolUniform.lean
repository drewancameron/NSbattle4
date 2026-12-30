module

public import ParticlePoolExact

/-! # Strict-cut variation uniformly in the finite pool size

Enlarging the cut reduces both the seed weight and the coefficient
of each old destination. Their combined loss equals the weight on
the new strip. Integrating over strict seeds cancels the rate bound. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace ParticleReview.Pool

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (m : ℕ) {z f : X → ℝ} {a b B : ℝ}

private theorem coefficients {p q : ℝ} (hpq : p ≤ q) (hq : q ≤ 1) :
    0 ≤ rate m q ∧ hold m q ≤ hold m p ∧ rate m q ≤ rate m p := by
  have hn := sub_nonneg.mpr hq
  have h (j : ℕ) : (1-q)^j ≤ (1-p)^j :=
    pow_le_pow_left₀ hn (sub_le_sub_left hpq _) _
  refine ⟨div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    pow_nonneg hn _) (by positivity), ?_, ?_⟩
  · exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (by positivity)
  · exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ =>
      Finset.sum_le_sum fun j _ => h j) (by positivity)

omit [IsProbabilityMeasure μ] in
private theorem mass_real (hz : Measurable z) (a : ℝ) :
    mass μ z a = μ.real {x | z x < a} :=
  integral_indicator_one (measurableSet_lt hz measurable_const)

private theorem mass_order (hz : Measurable z) (hab : a ≤ b) :
    mass μ z a ≤ mass μ z b ∧ mass μ z b ∈ Icc (0:ℝ) 1 := by
  rw [mass_real μ hz a, mass_real μ hz b]
  exact ⟨measureReal_mono (fun _ h => lt_of_lt_of_le h hab),
    measureReal_nonneg, measureReal_le_one⟩

private theorem strip_diff (hz : Measurable z) (hab : a ≤ b) :
    (∫ y, strip z a b y ∂μ) = mass μ z b - mass μ z a := by
  have hs : MeasurableSet {x | z x < a} := measurableSet_lt hz (measurable_const (a := a))
  have ht : MeasurableSet {x | z x < b} := measurableSet_lt hz (measurable_const (a := b))
  rw [mass_real μ hz a, mass_real μ hz b,
    ← measureReal_sdiff (s₁ := {x | z x < b}) (s₂ := {x | z x < a}) (fun _ h => lt_of_lt_of_le h hab) hs,
    ← integral_indicator_one (ht.diff hs)]
  simp [strip, indicator, and_comm]

/-- The seed may be outside both cuts. The bound has no division by
the mass of either section. -/
theorem op_rate_strip (hz : Measurable z) (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ B) (hab : a ≤ b) (x : X) :
    |op μ m z b f x - op μ m z a f x| ≤
      2 * B * rate m (mass μ z b) * ∫ y, strip z a b y ∂μ := by
  let p := mass μ z a
  let q := mass μ z b
  let u (t : ℝ) := ∫ y, if z y < t then f y else 0 ∂μ
  obtain ⟨hpq,hq⟩ := mass_order μ hz hab
  obtain ⟨hr,hh,hd⟩ := coefficients m hpq hq.2
  have hi : Integrable f μ := .of_bound hf.aestronglyMeasurable B (ae_of_all _ hb)
  have hi' (t : ℝ) : Integrable (fun y => if z y < t then f y else 0) μ :=
    hi.indicator (measurableSet_lt hz measurable_const)
  have hu : |u a| ≤ B * p := by
    change |∫ y, {x | z x < a}.indicator f y ∂μ| ≤ B * mass μ z a
    rw [integral_indicator (measurableSet_lt hz measurable_const), mass_real μ hz a,
      ← Real.norm_eq_abs]
    exact norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) (fun y _ => hb y)
  have hv : |u b - u a| ≤ B * (q-p) := by
    have hs : Integrable (strip z a b) μ := .of_bound
      (measurable_strip hz a b).aestronglyMeasurable 1 (ae_of_all _ (abs_strip_le z a b))
    unfold u p q
    rw [← strip_diff μ hz hab, ← integral_sub (hi' b) (hi' a), ← integral_const_mul,
      ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hs.const_mul _) (ae_of_all _ fun y => ?_)
    by_cases hy : z y < a
    · simp [strip,hy,hy.trans_le hab,not_le.mpr hy]
    · by_cases hy' : z y < b <;> simp [strip,hy,hy',not_lt.mp hy,hb]
  have he : op μ m z b f x - op μ m z a f x =
      rate m q * (u b - u a) - ((hold m p - hold m q) * f x +
        (rate m p - rate m q) * u a) := by
    rw [op_eq μ m hz hf hb b, op_eq μ m hz hf hb a]
    unfold p q u
    ring
  rw [he,strip_diff μ hz hab]
  refine (abs_sub _ _).trans ((add_le_add le_rfl (abs_add_le _ _)).trans ?_)
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hr, abs_of_nonneg (sub_nonneg.mpr hh),
    abs_of_nonneg (sub_nonneg.mpr hd)]
  refine (add_le_add (mul_le_mul_of_nonneg_left hv hr)
    (add_le_add (mul_le_mul_of_nonneg_left (hb x) (sub_nonneg.mpr hh))
      (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hd)))).trans_eq ?_
  change rate m q * (B * (q-p)) + ((hold m p - hold m q) * B +
    (rate m p - rate m q) * (B * p)) = 2 * B * rate m q * (q-p)
  linear_combination B * hold_add m p - B * hold_add m q

theorem op_variation (hz : Measurable z) (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ B) (hab : a ≤ b) :
    (∫ x in {x | z x < a}, |op μ m z b f x - op μ m z a f x| ∂μ) ≤
      2 * B * ∫ y, strip z a b y ∂μ := by
  obtain ⟨hpq,hq⟩ := mass_order μ hz hab
  have hr := (coefficients m hpq hq.2).1
  have hh := (pow_nonneg (sub_nonneg.mpr hq.2) m).trans (hold_bounds m hq).1
  have hc : mass μ z a * rate m (mass μ z b) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hpq hr).trans
      ((le_add_of_nonneg_left hh).trans_eq (hold_add m _))
  have hB : 0 ≤ B := by
    obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure μ
    exact (abs_nonneg _).trans (hb x)
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    (integrable_const _) (ae_of_all _ (op_rate_strip μ m hz hf hb hab))).trans ?_
  rw [setIntegral_const, smul_eq_mul, ← mass_real μ hz a, strip_diff μ hz hab]
  apply le_trans (le_of_eq (by ring : _ = (mass μ z a * rate m (mass μ z b)) *
    (2 * B * (mass μ z b - mass μ z a))))
  exact mul_le_of_le_one_left (mul_nonneg (by positivity) (sub_nonneg.mpr hpq)) hc

end ParticleReview.Pool
