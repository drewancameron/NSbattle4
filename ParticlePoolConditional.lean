module

public import ParticlePoolBounds
public import ParticlePoolBalance
public import ParticlePoolFormula
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # Mixing conditional pools over an auxiliary draw

The joint-law hypothesis is only needed to integrate against the prior.
Each pointwise estimate holds for arbitrary pairs of Markov kernels. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace ParticleReview.Pool

variable {X W : Type} [MeasurableSpace X] [MeasurableSpace W]
  (D : Kernel X W) (Q : Kernel W X) [IsMarkovKernel D] [IsMarkovKernel Q]
  (m : ℕ) {z f : X → ℝ} {a b B : ℝ}

/-- Draw the auxiliary variable, then run a finite conditional pool. -/
def step (z : X → ℝ) (a : ℝ) (f : X → ℝ) (x : X) :=
  ∫ w, op (Q w) m z a f x ∂D x

/-- Expectation after a single unconditional candidate given the auxiliary variable. -/
def redraw (f : X → ℝ) (x : X) := ∫ w, ∫ y, f y ∂Q w ∂D x

theorem abs_expect_le (μ : Measure X) [IsProbabilityMeasure μ] (hb : ∀ x, |f x| ≤ B) :
    |∫ x, f x ∂μ| ≤ B := by
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := μ) (f := f) (ae_of_all _ hb)

omit [IsMarkovKernel D] [IsMarkovKernel Q] in
theorem measurable_redraw (hf : Measurable f) : Measurable (redraw D Q f) :=
  hf.stronglyMeasurable.integral_kernel.integral_kernel.measurable

theorem abs_redraw_le (hb : ∀ x, |f x| ≤ B) (x : X) : |redraw D Q f x| ≤ B :=
  abs_expect_le (D x) (fun w => abs_expect_le (Q w) hb)

theorem abs_step_le (z : X → ℝ) (a : ℝ) (hb : ∀ x, |f x| ≤ B) (x : X) :
    |step D Q m z a f x| ≤ B :=
  abs_expect_le (D x) (fun w => abs_op_le (Q w) m z a hb x)

omit [IsMarkovKernel D] [IsMarkovKernel Q] in
theorem step_nonneg (z : X → ℝ) (a : ℝ) (h0 : 0 ≤ f) : 0 ≤ step D Q m z a f :=
  fun x => integral_nonneg fun w => op_nonneg (Q w) m z a h0 x

theorem measurable_conditional (hz : Measurable z) (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ B) :
    Measurable (fun t : (ℝ × X) × W => op (Q t.2) m z t.1.1 f t.1.2) := by
  have hi (g : X → ℝ) (hg : Measurable g) :
      Measurable (fun t : (ℝ × X) × W =>
        ∫ y, if z y < t.1.1 then g y else 0 ∂Q t.2) := by
    let K : Kernel ((ℝ × X) × W) X := Q.comap Prod.snd measurable_snd
    have hm : Measurable (fun u : ((ℝ × X) × W) × X =>
        if z u.2 < u.1.1.1 then g u.2 else 0) :=
      Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop))
        (by fun_prop) measurable_const
    exact (hm.stronglyMeasurable.integral_kernel_prod_right' (κ := K)).measurable
  simp_rw [op_eq _ m hz hf hb]
  have hq : Measurable (fun t : (ℝ × X) × W => mass (Q t.2) z t.1.1) :=
    hi (fun _ => 1) measurable_const
  have hg := hi f hf
  unfold hold rate
  fun_prop

theorem measurable_step (hz : Measurable z) (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) :
    Measurable (fun t : ℝ × X => step D Q m z t.1 f t.2) :=
  ((measurable_conditional Q m hz hf hb).stronglyMeasurable.integral_kernel_prod_right'
    (κ := D.comap Prod.snd measurable_snd)).measurable

theorem integrable_conditional (hz : Measurable z) (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ B) (a : ℝ) (x : X) :
    Integrable (fun w => op (Q w) m z a f x) (D x) := by
  have hm : Measurable (fun w => op (Q w) m z a f x) :=
    (measurable_conditional Q m hz hf hb).comp
      ((measurable_const (a := (a,x))).prodMk measurable_id)
  exact .of_bound hm.aestronglyMeasurable B (ae_of_all _ fun w => abs_op_le (Q w) m z a hb x)

private theorem integrable_aux (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) (x : X) :
    Integrable (fun w => ∫ y, f y ∂Q w) (D x) :=
  .of_bound hf.stronglyMeasurable.integral_kernel.aestronglyMeasurable B
    (ae_of_all _ fun w => abs_expect_le (Q w) hb)

theorem step_le (hz : Measurable z) (hf : Measurable f) (hb : ∀ x, |f x| ≤ B)
    (h0 : 0 ≤ f) (a : ℝ) (x : X) :
    step D Q m z a f x ≤ f x + m * redraw D Q f x := by
  have hi := (integrable_aux D Q hf hb x).const_mul (m : ℝ)
  refine (integral_mono (integrable_conditional D Q m hz hf hb a x)
    ((integrable_const (f x)).add hi) (fun w => op_le (Q w) m hz hf hb h0 a x)).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) hi, integral_const, probReal_univ, one_smul,
    integral_const_mul]
  rfl

def strip (z : X → ℝ) (a b : ℝ) (u : X) : ℝ :=
  if a ≤ z u ∧ z u < b then 1 else 0

theorem measurable_strip (hz : Measurable z) (a b : ℝ) : Measurable (strip z a b) :=
  Measurable.ite ((measurableSet_le measurable_const hz).inter
    (measurableSet_lt hz measurable_const)) measurable_const measurable_const

omit [MeasurableSpace X] in
theorem abs_strip_le (z : X → ℝ) (a b : ℝ) (x : X) : |strip z a b x| ≤ 1 := by
  unfold strip
  split <;> simp

theorem step_strip (hz : Measurable z) (hf : Measurable f) (hb : ∀ x, |f x| ≤ B)
    (hab : a ≤ b) (x : X) :
    |step D Q m z b f x - step D Q m z a f x| ≤
      2 * B * m * redraw D Q (strip z a b) x := by
  have h := integrable_conditional D Q m hz hf hb
  have hi := integrable_aux D Q (measurable_strip hz a b) (abs_strip_le z a b) x
  unfold step
  rw [← integral_sub (h b x) (h a x)]
  refine abs_integral_le_integral_abs.trans ((integral_mono ((h b x).sub (h a x)).abs
    (hi.const_mul (2 * B * m)) (fun w => op_strip (Q w) m hz hf hb hab x)).trans_eq ?_)
  rw [integral_const_mul]
  rfl

variable {π : Measure X} {ν : Measure W} [IsProbabilityMeasure π] [IsProbabilityMeasure ν]
  {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]

/-- Change the conditioning order using equality of the two joint laws. -/
theorem joint_integral (h : (π ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q) {g : X × W → ℝ}
    (hg : Measurable g) (hb : ∀ t, |g t| ≤ B) :
    (∫ x, ∫ w, g (x,w) ∂D x ∂π) = ∫ w, ∫ x, g (x,w) ∂Q w ∂ν := by
  have hi : Integrable g (π ⊗ₘ D) :=
    .of_bound hg.aestronglyMeasurable B (ae_of_all _ hb)
  have hs : Measurable (g ∘ Prod.swap) := hg.comp measurable_swap
  have hj : Integrable (g ∘ Prod.swap) (ν ⊗ₘ Q) :=
    .of_bound hs.aestronglyMeasurable B (ae_of_all _ fun p => hb _)
  rw [← Measure.integral_compProd hi]
  change _ = ∫ w, ∫ x, (g ∘ Prod.swap) (w,x) ∂Q w ∂ν
  rw [← Measure.integral_compProd hj, ← h,
    integral_map measurable_swap.aemeasurable hs.aestronglyMeasurable]
  rfl

theorem redraw_invariant (h : (π ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) :
    (∫ x, redraw D Q f x ∂π) = ∫ x, f x ∂π := by
  have hg : Measurable (fun t : X × W => ∫ y, f y ∂Q t.2) :=
    (hf.stronglyMeasurable.integral_kernel (κ := Q)).measurable.comp measurable_snd
  have h₁ := joint_integral h hg (fun t => abs_expect_le (Q t.2) hb)
  have h₂ := joint_integral h (hf.comp measurable_fst) (fun t => hb t.1)
  simp only [integral_const, probReal_univ, one_smul, Function.comp_apply] at h₁ h₂
  exact h₁.trans h₂.symm

theorem integrated_strip (h : (π ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q)
    (hz : Measurable z) (hf : Measurable f) (hb : ∀ x, |f x| ≤ B)
    (hab : a ≤ b) :
    (∫ x, |step D Q m z b f x - step D Q m z a f x| ∂π) ≤
      2 * B * m * ∫ x, strip z a b x ∂π := by
  have hs := measurable_strip hz a b
  have ht := abs_strip_le z a b
  have hi : Integrable (redraw D Q (strip z a b)) π :=
    .of_bound (measurable_redraw D Q hs).aestronglyMeasurable 1
      (ae_of_all _ (abs_redraw_le D Q ht))
  refine (integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg _)
    (hi.const_mul (2 * B * m)) (ae_of_all _ (step_strip D Q m hz hf hb hab))).trans_eq ?_
  rw [integral_const_mul, redraw_invariant h hs ht]

variable {g : X → ℝ} {C : ℝ}

private theorem step_pair (h : (π ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q)
    (hz : Measurable z) (hf : Measurable f) (hb : ∀ x, |f x| ≤ B)
    (hg : Measurable g) (hc : ∀ x, |g x| ≤ C) (a : ℝ) :
    (∫ x, (if z x < a then f x else 0) * step D Q m z a g x ∂π) =
      ∫ w, ∫ x, (if z x < a then f x else 0) * op (Q w) m z a g x ∂Q w ∂ν := by
  let u := fun t : X × W =>
    (if z t.1 < a then f t.1 else 0) * op (Q t.2) m z a g t.1
  have hm : Measurable u :=
    (Measurable.ite (measurableSet_lt (hz.comp measurable_fst) measurable_const)
      (hf.comp measurable_fst) measurable_const).mul
      ((measurable_conditional Q m hz hg hc).comp
        (((measurable_const (a := a)).prodMk measurable_fst).prodMk measurable_snd))
  have hu (t) : |u t| ≤ B * C := by
    unfold u
    rw [abs_mul]
    refine mul_le_mul ?_ (abs_op_le _ _ _ _ hc _) (abs_nonneg _) ((abs_nonneg _).trans (hb t.1))
    split
    · exact hb _
    · rw [abs_zero]
      exact (abs_nonneg _).trans (hb t.1)
  simp_rw [step, ← integral_const_mul]
  exact joint_integral h hm hu

/-- Strict-cut detailed balance of the mixed pool for bounded measurable tests. -/
theorem step_balance (h : (π ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q)
    (hz : Measurable z) (hf : Measurable f) (hb : ∀ x, |f x| ≤ B)
    (hg : Measurable g) (hc : ∀ x, |g x| ≤ C) (a : ℝ) :
    (∫ x, (if z x < a then f x else 0) * step D Q m z a g x ∂π) =
    (∫ x, (if z x < a then g x else 0) * step D Q m z a f x ∂π) := by
  rw [step_pair m h hz hf hb hg hc a, step_pair m h hz hg hc hf hb a]
  apply integral_congr_ae
  filter_upwards with w
  simpa only [ite_mul,zero_mul] using balance m (Q w) hz hg hf hc hb a

end ParticleReview.Pool
