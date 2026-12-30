module

public import ParticlePoolAverage
public import ParticlePoolScalar

/-! # The exact conditional expectation of a finite pool

Remove one candidate index in turn. On failure the remaining pool gives
the very same average. Thus each failed index contributes one further copy
of that average, while each passing index contributes its own value.
-/

@[expose] public section
noncomputable section
open MeasureTheory
namespace ParticleReview.Pool

variable {X : Type} {m : ℕ} {z f : X → ℝ}

private theorem avg_delete (m : ℕ) (z : X → ℝ) (a : ℝ) (f : X → ℝ)
    (x : X) (y : Fin (m+1) → X) :
    ((m:ℝ)+1+1) * avg z a f x y = f x +
      ∑ i : Fin (m+1), ((if z (y i) < a then f (y i) else 0) +
        (1 - (if z (y i) < a then (1:ℝ) else 0)) * avg z a f x (y ∘ i.succAbove)) := by
  let b (i : Fin (m+1)) := if z (y i) < a then (1:ℝ) else 0
  let g (i : Fin (m+1)) := if z (y i) < a then f (y i) else 0
  have key (i : Fin (m+1)) : (1 - b i) * avg z a f x (y ∘ i.succAbove) =
      (1 - b i) * avg z a f x y := by
    by_cases h : z (y i) < a
    · simp [b, h]
    · congr 1
      change _ = (f x + ∑ j, g j) / (1 + ∑ j, b j)
      rw [Fin.sum_univ_succAbove g i, Fin.sum_univ_succAbove b i,
        show g i = 0 from ite_eq_right h, show b i = 0 from ite_eq_right h, zero_add, zero_add]
      rfl
  change _ = f x + ∑ i, (g i + (1 - b i) * avg z a f x (y ∘ i.succAbove))
  simp_rw [key]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Nat.cast_add, Nat.cast_one]
  have hp : 0 < 1 + ∑ i, b i := by
    have hn : ∀ i, 0 ≤ b i := by intro i; unfold b; split <;> simp
    exact add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => hn i)
  have hv : (1 + ∑ i, b i) * avg z a f x y = f x + ∑ i, g i :=
    mul_div_cancel₀ _ hp.ne'
  linear_combination hv

variable [MeasurableSpace X]

private theorem delete_expectation (μ : Measure X) [IsProbabilityMeasure μ]
    (i : Fin (m+1)) {g d : X → ℝ} {u : (Fin m → X) → ℝ}
    (hg : Integrable g μ) (hd : Integrable d μ)
    (hu : Integrable u (Measure.pi fun _ => μ)) :
    Integrable (fun y : Fin (m+1) → X => g (y i) + d (y i) * u (y ∘ i.succAbove))
      (Measure.pi fun _ => μ) ∧
    (∫ y : Fin (m+1) → X, g (y i) + d (y i) * u (y ∘ i.succAbove) ∂Measure.pi fun _ => μ) =
      (∫ t, g t ∂μ) + (∫ t, d t ∂μ) * (∫ y, u y ∂Measure.pi fun _ => μ) := by
  let ν : Measure (Fin m → X) := Measure.pi fun _ => μ
  let v (p : X × (Fin m → X)) := g p.1 + d p.1 * u p.2
  have h := measurePreserving_piFinSuccAbove (fun _ => μ) i
  have h1 : Integrable (fun p => g p.1) (μ.prod ν) := hg.comp_fst ν
  have h2 : Integrable (fun p => d p.1 * u p.2) (μ.prod ν) := hd.mul_prod hu
  constructor
  · exact (h.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr (h1.add h2)
  · refine (h.integral_comp' v).trans ?_
    unfold v
    rw [integral_add h1 h2, integral_prod_mul, integral_fun_fst]
    simp [ν]

private theorem op_delete (μ : Measure X) [IsProbabilityMeasure μ] (m : ℕ)
    (hz : Measurable z) (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) (a : ℝ) (x : X) :
    ((m:ℝ)+1+1) * op μ (m+1) z a f x = f x + ((m:ℝ)+1) *
      ((∫ t, if z t < a then f t else 0 ∂μ) +
       (1 - (∫ t, if z t < a then (1:ℝ) else 0 ∂μ)) * op μ m z a f x) := by
  let g (t : X) := if z t < a then f t else 0
  let b (t : X) := if z t < a then (1:ℝ) else 0
  let d (t : X) := 1 - b t
  have hs : MeasurableSet {t | z t < a} := measurableSet_lt hz measurable_const
  have hi : Integrable f μ := .of_bound hf.aestronglyMeasurable B
    (ae_of_all _ fun t => by simpa using hb t)
  have hg : Integrable g μ := hi.indicator hs
  have h1 : Integrable (fun _ => (1:ℝ)) μ := integrable_const _
  have hb' : Integrable b μ := h1.indicator hs
  have hd : Integrable d μ := h1.sub hb'
  have hd' : (∫ t, d t ∂μ) = 1 - ∫ t, b t ∂μ := by
    unfold d
    rw [integral_sub h1 hb']
    simp
  let v (i : Fin (m+1)) (y : Fin (m+1) → X) :=
    g (y i) + d (y i) * avg z a f x (y ∘ i.succAbove)
  let ν : Measure (Fin (m+1) → X) := Measure.pi fun _ => μ
  have hv (i : Fin (m+1)) := delete_expectation μ i hg hd (integrable_avg μ m hz hf hb a x)
  have hv1 : ∀ i ∈ Finset.univ, Integrable (v i) ν := fun i _ => (hv i).1
  have hv2 (i : Fin (m+1)) :
      (∫ y, v i y ∂ν) = (∫ t, g t ∂μ) + (∫ t, d t ∂μ) * op μ m z a f x := (hv i).2
  calc
    _ = ∫ y, f x + ∑ i, v i y ∂ν := by
      unfold op
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ (avg_delete m z a f x))
    _ = _ := by
      rw [integral_add (integrable_const _) (integrable_finsetSum _ hv1),
        integral_finsetSum _ hv1]
      simp [hv2, hd', g, b, mul_add]

/-- Integral of the average over iid candidates. No positivity of the
passing probability or strict eligibility of the seed is required. -/
theorem op_eq (μ : Measure X) [IsProbabilityMeasure μ] (m : ℕ)
    (hz : Measurable z) (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) (a : ℝ) (x : X) :
    op μ m z a f x = hold m (mass μ z a) * f x +
      rate m (mass μ z a) * (∫ t, if z t < a then f t else 0 ∂μ) := by
  induction m with
  | zero => simp [op, avg]
  | succ m ih =>
    apply mul_left_cancel₀ (show (m:ℝ)+1+1 ≠ 0 by positivity)
    rw [mul_add, ← mul_assoc _ (hold _ _), ← mul_assoc _ (rate _ _),
      hold_succ, rate_succ, op_delete μ m hz hf hb a x, ih]
    unfold mass
    ring

end ParticleReview.Pool
