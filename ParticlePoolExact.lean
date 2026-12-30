module

public import ParticlePoolLimit

/-! # Balance and integrated variation of an exact auxiliary Gibbs move

Changing the cut adds a strip of destinations. On each section, the
change of mean times the smaller mass equals the integral on that strip
of the mark centred at the larger section's mean. This argument also
works for null sections with the seed fallback.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace ParticleReview.Pool

variable {X W : Type} [MeasurableSpace X] [MeasurableSpace W]
    {π : Measure X} {ν : Measure W} [IsProbabilityMeasure π] [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z f g : X → ℝ} {a b B C : ℝ}

private theorem exact_pair (h : (π ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q)
    (hz : Measurable z) (hf : Measurable f) (hb : ∀ x, |f x| ≤ B)
    (hg : Measurable g) (hc : ∀ x, |g x| ≤ C) (a : ℝ) :
    (∫ x, (if z x < a then f x else 0) * sectionStep D Q z a g x ∂π) =
      ∫ w, ∫ x, (if z x < a then f x else 0) * sectionMean (Q w) z a g x ∂Q w ∂ν := by
  let u := fun t : X × W =>
    (if z t.1 < a then f t.1 else 0) * sectionMean (Q t.2) z a g t.1
  have hm : Measurable u :=
    (Measurable.ite (measurableSet_lt (hz.comp measurable_fst) measurable_const)
      (hf.comp measurable_fst) measurable_const).mul (measurable_sectionMean Q hz hg a)
  have hu (t) : |u t| ≤ B * C := by
    unfold u
    rw [abs_mul]
    refine mul_le_mul ?_ (abs_sectionMean_le _ hz hc _ _) (abs_nonneg _) ((abs_nonneg _).trans (hb t.1))
    split
    · exact hb _
    · rw [abs_zero]
      exact (abs_nonneg _).trans (hb t.1)
  simp_rw [sectionStep, ← integral_const_mul]
  exact joint_integral h hm hu

/-- Detailed balance against the unnormalised strict prior. -/
theorem sectionStep_balance (h : (π ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q)
    (hz : Measurable z) (hf : Measurable f) (hb : ∀ x, |f x| ≤ B)
    (hg : Measurable g) (hc : ∀ x, |g x| ≤ C) (a : ℝ) :
    (∫ x, (if z x < a then f x else 0) * sectionStep D Q z a g x ∂π) =
    (∫ x, (if z x < a then g x else 0) * sectionStep D Q z a f x ∂π) := by
  rw [exact_pair h hz hf hb hg hc a, exact_pair h hz hg hc hf hb a]
  apply integral_congr_ae
  filter_upwards with w
  by_cases hw : mass (Q w) z a = 0
  · simp only [sectionMean, hw, ↓reduceIte]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : z x < a <;> simp [hx,mul_comm]
  · simp only [sectionMean, hw, ↓reduceIte]
    rw [integral_mul_const, integral_mul_const, ← mul_div_assoc, ← mul_div_assoc, mul_comm]

theorem sectionStep_one (D : Kernel X W) [IsMarkovKernel D] (Q : Kernel W X)
    (z : X → ℝ) (a : ℝ) (x : X) :
    sectionStep D Q z a (fun _ => 1) x = 1 := by
  have he (w : W) : sectionMean (Q w) z a (fun _ => 1) x = 1 := by
    unfold sectionMean mass
    split
    · rfl
    next h => exact div_self h
  simp [sectionStep,he]

theorem sectionStep_invariant (h : (π ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q)
    (hz : Measurable z) (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) (a : ℝ) :
    (∫ x in {x | z x < a}, sectionStep D Q z a f x ∂π) =
      ∫ x in {x | z x < a}, f x ∂π := by
  have hh := sectionStep_balance h hz (f := fun _ => 1) measurable_const (B := 1)
    (fun _ => by simp) hf hb a
  have hs : MeasurableSet {x | z x < a} := measurableSet_lt hz measurable_const
  rw [← integral_indicator hs, ← integral_indicator hs]
  simpa only [sectionStep_one, mul_one, ite_mul, one_mul, zero_mul, Set.indicator,
    mem_ofPred_eq] using hh

variable (μ : Measure X) [IsProbabilityMeasure μ]

private theorem mass_times_mean (hz : Measurable z) (hb : ∀ x, |f x| ≤ B) (a : ℝ) (x : X) :
    mass μ z a * sectionMean μ z a f x = ∫ y, if z y < a then f y else 0 ∂μ := by
  unfold sectionMean
  split
  next h =>
    have hs : MeasurableSet {y | z y < a} := measurableSet_lt hz measurable_const
    have hm : μ.real {y | z y < a} = 0 := (integral_indicator_one hs).symm.trans h
    rw [h,zero_mul]
    change 0 = ∫ y, {y | z y < a}.indicator f y ∂μ
    rw [integral_indicator hs]
    have hi := norm_setIntegral_le_of_norm_le_const (μ := μ) (f := f)
      (s := {y | z y < a}) (measure_lt_top _ _) (C := B) (fun y _ => by simpa using hb y)
    rw [hm, mul_zero, Real.norm_eq_abs, abs_nonpos_iff] at hi
    exact hi.symm
  next h => exact mul_div_cancel₀ _ h

private theorem centered_cut (hz : Measurable z) (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ B) (a c : ℝ) (x : X) :
    (∫ y, if z y < a then f y - c else 0 ∂μ) =
      mass μ z a * (sectionMean μ z a f x - c) := by
  have hs : MeasurableSet {y | z y < a} := measurableSet_lt hz measurable_const
  have hi : Integrable f μ := .of_bound hf.aestronglyMeasurable B (ae_of_all _ hb)
  have hi1 : Integrable (fun y => if z y < a then f y else 0) μ := hi.indicator hs
  have hi2 : Integrable (fun y => if z y < a then (1:ℝ) else 0) μ :=
    (integrable_const _).indicator hs
  rw [mul_sub, mass_times_mean μ hz hb, mass, ← integral_mul_const,
    ← integral_sub hi1 (hi2.mul_const c)]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : z y < a <;> simp [hy]

/-- Multiplication by the smaller mass gives a centred strip integral.
The equality holds for every seed, including on null sections. -/
theorem sectionMean_strip (hz : Measurable z) (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ B) (hab : a ≤ b) (x : X) :
    mass μ z a * (sectionMean μ z b f x - sectionMean μ z a f x) =
      ∫ y, strip z a b y * (f y - sectionMean μ z b f x) ∂μ := by
  let c := sectionMean μ z b f x
  have hi : Integrable f μ := .of_bound hf.aestronglyMeasurable B (ae_of_all _ hb)
  have hj (u : ℝ) : Integrable (fun y => if z y < u then f y - c else 0) μ :=
    (hi.sub (integrable_const c)).indicator (measurableSet_lt hz measurable_const)
  calc
    _ = (∫ y, if z y < b then f y - c else 0 ∂μ) -
        (∫ y, if z y < a then f y - c else 0 ∂μ) := by
      rw [centered_cut μ hz hf hb b c x, centered_cut μ hz hf hb a c x]
      unfold c
      ring
    _ = _ := by
      rw [← integral_sub (hj b) (hj a)]
      apply integral_congr_ae
      filter_upwards with y
      by_cases hy : z y < a
      · simp [strip,hy,hy.trans_le hab,not_le.mpr hy]
      · by_cases hy' : z y < b <;> simp [strip,hy,hy',not_lt.mp hy,c]

theorem sectionMean_variation (hz : Measurable z) (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ B) (hab : a ≤ b) :
    (∫ x in {x | z x < a}, |sectionMean μ z b f x - sectionMean μ z a f x| ∂μ) ≤
      2 * B * ∫ y, strip z a b y ∂μ := by
  have hs : MeasurableSet {y | z y < a} := measurableSet_lt hz measurable_const
  have hm : mass μ z a = μ.real {y | z y < a} := integral_indicator_one hs
  have hp : 0 ≤ mass μ z a := hm.symm ▸ measureReal_nonneg
  have h0 (y : X) : 0 ≤ strip z a b y := by unfold strip; split <;> simp
  have hi : Integrable (strip z a b) μ := .of_bound
    (measurable_strip hz a b).aestronglyMeasurable 1 (ae_of_all _ (abs_strip_le z a b))
  have hd (x : X) (y : X) : |f y - sectionMean μ z b f x| ≤ 2 * B := by
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (hb y) (abs_sectionMean_le μ hz hb b x))
  have he (x : X) : mass μ z a * |sectionMean μ z b f x - sectionMean μ z a f x| ≤
      2 * B * ∫ y, strip z a b y ∂μ := by
    rw [← abs_of_nonneg hp, ← abs_mul, sectionMean_strip μ hz hf hb hab x,
      ← Real.norm_eq_abs, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hi.const_mul _) (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h0 y), mul_comm]
    exact mul_le_mul_of_nonneg_right (hd x y) (h0 y)
  rcases hp.eq_or_lt with h|h
  · obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure μ
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
      (integrable_const _) (ae_of_all _ fun y => (abs_sub _ _).trans
        (add_le_add (abs_sectionMean_le μ hz hb b y) (abs_sectionMean_le μ hz hb a y)))).trans ?_
    rw [setIntegral_const, smul_eq_mul, ← hm, ← h, zero_mul]
    simpa only [← h, zero_mul] using he x
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    (integrable_const _) (ae_of_all _ fun y => (le_div_iff₀ h).mpr
      ((mul_comm _ _).trans_le (he y)))).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, ← hm, mul_div_cancel₀ _ h.ne']

/-- A strip estimate integrated over the old strict section survives the
auxiliary draw. Section masses can vanish or be arbitrarily small. -/
theorem averaged_variation (h : (π ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q)
    (hz : Measurable z) (F : ℝ → X × W → ℝ) (hm : ∀ c, Measurable (F c))
    (hb : ∀ c t, |F c t| ≤ B)
    (hv : ∀ w, (∫ x in {x | z x < a}, |F b (x,w) - F a (x,w)| ∂Q w) ≤
      2 * B * ∫ y, strip z a b y ∂Q w) :
    (∫ x in {x | z x < a}, |(∫ w, F b (x,w) ∂D x) - ∫ w, F a (x,w) ∂D x| ∂π) ≤
      2 * B * ∫ y, strip z a b y ∂π := by
  let u (t : X × W) := if z t.1 < a then
    |F b t - F a t| else 0
  have hs : MeasurableSet {x | z x < a} := measurableSet_lt hz measurable_const
  have hu : Measurable u := Measurable.ite
    (measurableSet_lt (hz.comp measurable_fst) measurable_const)
    (continuous_abs.measurable.comp ((hm b).sub (hm a))) measurable_const
  have hu0 (t) : 0 ≤ u t := by unfold u; split <;> simp
  have huB (t : X × W) : |u t| ≤ B + B := by
    rw [abs_of_nonneg (hu0 t)]
    unfold u
    split
    · exact (abs_sub _ _).trans (add_le_add (hb b t) (hb a t))
    · have := (abs_nonneg _).trans (hb a t)
      positivity
  have hi : Integrable (fun x => ∫ w, u (x,w) ∂D x) π :=
    .of_bound (hu.stronglyMeasurable.integral_kernel_prod_right' (κ := D)).aestronglyMeasurable
      (B+B) (ae_of_all _ fun x => abs_expect_le (D x) (fun w => huB (x,w)))
  have ht := measurable_strip hz a b
  have htB := abs_strip_le z a b
  have hj : Integrable (fun w => ∫ x, strip z a b x ∂Q w) ν :=
    .of_bound ht.stronglyMeasurable.integral_kernel.aestronglyMeasurable
      1 (ae_of_all _ fun w => abs_expect_le (Q w) htB)
  rw [← integral_indicator hs]
  calc
    _ ≤ ∫ x, ∫ w, u (x,w) ∂D x ∂π := by
      refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_) hi (ae_of_all _ fun x => ?_)
      · simp only [Pi.zero_apply, Set.indicator]
        split <;> simp
      by_cases hx : z x < a
      · have hk (c : ℝ) : Integrable (fun w => F c (x,w)) (D x) :=
          .of_bound ((hm c).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable B
            (ae_of_all _ fun w => hb c (x,w))
        simp only [Set.indicator,mem_ofPred_eq,hx,↓reduceIte,u]
        rw [← integral_sub (hk b) (hk a)]
        exact abs_integral_le_integral_abs
      · rw [Set.indicator_of_notMem (show x ∉ {x | z x < a} from hx)]
        exact integral_nonneg fun w => hu0 (x,w)
    _ = ∫ w, ∫ x, u (x,w) ∂Q w ∂ν := joint_integral h hu huB
    _ ≤ ∫ w, 2 * B * (∫ x, strip z a b x ∂Q w) ∂ν := by
      refine integral_mono_of_nonneg (ae_of_all _ fun w =>
        integral_nonneg fun x => hu0 (x,w)) (hj.const_mul _) (ae_of_all _ fun w => ?_)
      have he := hv w
      rw [← integral_indicator hs] at he
      exact he
    _ = _ := by
      rw [integral_const_mul]
      have he := joint_integral h (ht.comp measurable_fst) (fun t => htB t.1)
      simp only [Function.comp_apply, integral_const, probReal_univ, one_smul] at he
      rw [he]

/-- Integrated variation on the smaller cut for an arbitrary auxiliary
disintegration. The bound only involves the prior mass of the strip. -/
theorem sectionStep_variation (h : (π ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q)
    (hz : Measurable z) (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) (hab : a ≤ b) :
    (∫ x in {x | z x < a}, |sectionStep D Q z b f x - sectionStep D Q z a f x| ∂π) ≤
      2 * B * ∫ y, strip z a b y ∂π :=
  averaged_variation h hz (fun c t => sectionMean (Q t.2) z c f t.1)
    (measurable_sectionMean Q hz hf) (fun c t => abs_sectionMean_le _ hz hb c t.1)
    (fun w => sectionMean_variation (Q w) hz hf hb hab)

end ParticleReview.Pool
