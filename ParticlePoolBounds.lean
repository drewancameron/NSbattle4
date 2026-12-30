module

public import ParticlePoolAverage

/-! # Domination and strict-cut variation for finite pools

Every bound is at a fixed seed, including seeds on the boundary.
Only the fresh indices can change eligibility. -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace ParticleReview.Pool

variable {X : Type} {m : ℕ} {z f : X → ℝ} {a b B : ℝ}

theorem avg_nonneg (z : X → ℝ) (a : ℝ) (h0 : ∀ x, 0 ≤ f x) (x : X) (y : Fin m → X) :
    0 ≤ avg z a f x y :=
  div_nonneg (add_nonneg (h0 x) (Finset.sum_nonneg fun _ _ => ite_nonneg (h0 _) le_rfl))
    (denom_pos z a y).le

theorem avg_le (z : X → ℝ) (a : ℝ) (h0 : ∀ x, 0 ≤ f x) (x : X) (y : Fin m → X) :
    avg z a f x y ≤ f x + ∑ i, f (y i) := by
  unfold avg
  refine (div_le_self (add_nonneg (h0 x) (Finset.sum_nonneg fun _ _ =>
    ite_nonneg (h0 _) le_rfl)) (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
    ite_nonneg zero_le_one le_rfl))).trans ?_
  exact add_le_add le_rfl (Finset.sum_le_sum fun i _ => by split <;> simp [h0])

theorem avg_congr (z : X → ℝ) (a : ℝ) {g : X → ℝ} {x : X} (hx : f x = g x)
    (h : ∀ u, z u < a → f u = g u) (y : Fin m → X) :
    avg z a f x y = avg z a g x y := by
  unfold avg
  rw [hx]
  congr 2
  exact Finset.sum_congr rfl fun i _ => by
    by_cases hi : z (y i) < a <;> simp [hi, h]

theorem avg_strip (z : X → ℝ) (hb : ∀ x, |f x| ≤ B) (hab : a ≤ b)
    (x : X) (y : Fin m → X) :
    |avg z b f x y - avg z a f x y| ≤
      2 * B * ∑ i, if a ≤ z (y i) ∧ z (y i) < b then (1 : ℝ) else 0 := by
  by_cases h : ∃ i, a ≤ z (y i) ∧ z (y i) < b
  · obtain ⟨i, hi⟩ := h
    have h1 : (1 : ℝ) ≤ ∑ j, if a ≤ z (y j) ∧ z (y j) < b then (1 : ℝ) else 0 := by
      simpa only [ite_eq_left hi] using Finset.single_le_sum
        (f := fun j => if a ≤ z (y j) ∧ z (y j) < b then (1 : ℝ) else 0)
        (fun _ _ => ite_nonneg zero_le_one le_rfl) (Finset.mem_univ i)
    refine (abs_sub _ _).trans ((add_le_add (abs_avg_le z b hb x y)
      (abs_avg_le z a hb x y)).trans ?_)
    rw [← two_mul]
    exact le_mul_of_one_le_right (mul_nonneg (by norm_num) ((abs_nonneg _).trans (hb x))) h1
  · have hn (i : Fin m) : ¬ (a ≤ z (y i) ∧ z (y i) < b) := fun hi => h ⟨i, hi⟩
    have he (i : Fin m) : z (y i) < b ↔ z (y i) < a :=
      ⟨fun hi => lt_of_not_ge fun ha => hn i ⟨ha, hi⟩, fun hi => hi.trans_le hab⟩
    simp only [hn, ite_false, Finset.sum_const_zero, mul_zero]
    simp [avg, he]

variable [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (m : ℕ)

theorem integrable_pool_sum (hf : Integrable f μ) :
    Integrable (fun y : Fin m → X => ∑ i, f (y i)) (Measure.pi fun _ => μ) :=
  integrable_finsetSum _ fun i _ =>
    ((measurePreserving_eval (fun _ : Fin m => μ) i).integrable_comp
      hf.aestronglyMeasurable).mpr hf

theorem integral_pool_sum (hf : Integrable f μ) :
    (∫ y : Fin m → X, ∑ i, f (y i) ∂Measure.pi fun _ => μ) = m * ∫ u, f u ∂μ := by
  have h (i : Fin m) := measurePreserving_eval (fun _ : Fin m => μ) i
  have he (i : Fin m) :
      (∫ y : Fin m → X, f (y i) ∂Measure.pi fun _ => μ) = ∫ u, f u ∂μ := by
    conv_rhs => rw [← (h i).map_eq]
    rw [integral_map (h i).measurable.aemeasurable
      (by rw [(h i).map_eq]; exact hf.aestronglyMeasurable)]
  have hi (i : Fin m) : Integrable (fun y : Fin m → X => f (y i)) (Measure.pi fun _ => μ) :=
    ((h i).integrable_comp hf.aestronglyMeasurable).mpr hf
  rw [integral_finsetSum _ fun i _ => hi i]
  simp [he]


omit [IsProbabilityMeasure μ] in
theorem op_nonneg (z : X → ℝ) (a : ℝ) (h0 : ∀ x, 0 ≤ f x) (x : X) :
    0 ≤ op μ m z a f x :=
  integral_nonneg (fun y => avg_nonneg z a h0 x y)

omit [IsProbabilityMeasure μ] in
theorem op_congr (z : X → ℝ) (a : ℝ) {g : X → ℝ} {x : X} (hx : f x = g x)
    (h : ∀ u, z u < a → f u = g u) : op μ m z a f x = op μ m z a g x := by
  unfold op
  rw [funext (avg_congr z a hx h)]

theorem op_le_integrable (z : X → ℝ) (hf : Integrable f μ) (h0 : ∀ x, 0 ≤ f x)
    (a : ℝ) (x : X) :
    op μ m z a f x ≤ f x + m * ∫ u, f u ∂μ := by
  refine (integral_mono_of_nonneg (ae_of_all _ (avg_nonneg z a h0 x))
    ((integrable_const (f x)).add (integrable_pool_sum μ m hf))
    (ae_of_all _ (avg_le z a h0 x))).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) (integrable_pool_sum μ m hf),
    integral_const, probReal_univ, one_smul, integral_pool_sum μ m hf]

theorem op_le (hz : Measurable z) (hf : Measurable f) (hb : ∀ x, |f x| ≤ B)
    (h0 : ∀ x, 0 ≤ f x) (a : ℝ) (x : X) :
    op μ m z a f x ≤ f x + m * ∫ u, f u ∂μ := by
  have hi : Integrable f μ := .of_bound hf.aestronglyMeasurable B (ae_of_all _ hb)
  refine (integral_mono (integrable_avg μ m hz hf hb a x)
    ((integrable_const (f x)).add (integrable_pool_sum μ m hi)) (avg_le z a h0 x)).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) (integrable_pool_sum μ m hi),
    integral_const, probReal_univ, one_smul, integral_pool_sum μ m hi]

theorem op_strip (hz : Measurable z) (hf : Measurable f) (hb : ∀ x, |f x| ≤ B)
    (hab : a ≤ b) (x : X) :
    |op μ m z b f x - op μ m z a f x| ≤
      2 * B * m * ∫ u, if a ≤ z u ∧ z u < b then (1 : ℝ) else 0 ∂μ := by
  let g := fun u => if a ≤ z u ∧ z u < b then (1 : ℝ) else 0
  have hg : Measurable g := Measurable.ite ((measurableSet_le measurable_const hz).inter
    (measurableSet_lt hz measurable_const)) measurable_const measurable_const
  have hi : Integrable g μ := .of_bound hg.aestronglyMeasurable 1
    (ae_of_all _ fun u => by unfold g; split <;> simp)
  have h := integrable_avg μ m hz hf hb
  unfold op
  rw [← integral_sub (h b x) (h a x)]
  refine abs_integral_le_integral_abs.trans ((integral_mono ((h b x).sub (h a x)).abs
    ((integrable_pool_sum μ m hi).const_mul (2 * B)) (avg_strip z hb hab x)).trans_eq ?_)
  rw [integral_const_mul, integral_pool_sum μ m hi, mul_assoc (2 * B)]

end ParticleReview.Pool
