module

public import RecordComparisonRegular

/-! # Fixed-depth expansion of the physical comparison error (G2T.54–59) -/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace NestedSampling
variable {d : ℕ}

/-- The depth-k contribution of a field at a fixed terminal pair. The outermost
generator corresponds to the earliest integration time. -/
def comparisonSimplexIntegral (M : Model d) (X : ℝ → (Point d → ℝ) → ℝ) (t : ℝ)
    (f : Point d → ℝ) (k : ℕ) : ℝ :=
  ∫ u in timeSimplex k 0 t, X (comparisonTime t u) (orderedResponse M u f)

theorem comparisonSimplexIntegral_zero (M : Model d) (X : ℝ → (Point d → ℝ) → ℝ)
    (t : ℝ) (f : Point d → ℝ) : comparisonSimplexIntegral M X t f 0 = X t f := by
  have hzero : timeSimplex 0 0 t = univ := by ext u; simp [timeSimplex, StrictMono]
  simp [comparisonSimplexIntegral, hzero, comparisonTime, orderedResponse, measureReal_def, volume_pi]

private theorem comparisonSimplexIntegral_step (M : Model d) (n : ℕ)
    (ω : Noise M.toSamplerData n) {t : ℝ} (ht : 0 ≤ t) {f : Point d → ℝ}
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) (k : ℕ) :
    let E := recordComparisonError M n ω
    let R := recordComparisonResidual M n ω
    let T (l : ℕ) (u : Fin l → ℝ) := comparisonTime t u
    let G (l : ℕ) (u : Fin l → ℝ) := orderedResponse M u f
    IntegrableOn (fun u => E (T k u) (G k u)) (timeSimplex k 0 t) →
    IntegrableOn (fun u => R (T k u) (G k u)) (timeSimplex k 0 t) →
    IntegrableOn (fun u => E (T (k+1) u) (G (k+1) u)) (timeSimplex (k+1) 0 t) →
    comparisonSimplexIntegral M E t f k = comparisonSimplexIntegral M R t f k +
      comparisonSimplexIntegral M E t f (k+1) := by
  intro E R T G hE hR hE'
  have hs (u : Fin k → ℝ) (hu : u ∈ timeSimplex k 0 t) : 0 ≤ T k u :=
    (comparisonTime_mem (H := t) ⟨ht, le_rfl⟩ hu).1
  have he (u : Fin k → ℝ) (hu : u ∈ timeSimplex k 0 t) :
      (∫ v in Ioo 0 (T k u), E (T (k+1) (Fin.cons v u)) (G (k+1) (Fin.cons v u))) =
      E (T k u) (G k u) - R (T k u) (G k u) := by
    obtain ⟨m,hm⟩ := M.minimum_zero
    have hg : Measurable (G k u) := by
      have h := measurable_orderedResponse_of_angular M hm
        (fun a g _ _ => M.tau_eq_massAngularTrace hm a g) (u := fun _ : Unit => u)
        (fun _ => measurable_const) (fun _ i => (hu.2 i).1) hf hb
      exact h.comp ((measurable_const (a := ())).prodMk measurable_id)
    have bg := abs_orderedResponse_le_of_surface_unit M (surface_unit_of_model M) le_rfl hu hb
    have h := centeredRecord_sub_backwardNoise_eq_residual_add_integral M n ω (hs u hu) hg bg
    rw [intervalIntegral.integral_of_le (hs u hu), integral_Ioc_eq_integral_Ioo] at h
    dsimp only [G, T, comparisonTime, Fin.cons_zero]
    simp only [orderedResponse_cons]
    exact eq_sub_of_add_eq' h.symm
  have hsucc : comparisonSimplexIntegral M E t f (k+1) =
      comparisonSimplexIntegral M E t f k - comparisonSimplexIntegral M R t f k := by
    change (∫ u in timeSimplex (k+1) 0 t, E (T (k+1) u) (G (k+1) u)) = _
    rw [integral_timeSimplex_cons _ _ hE', setIntegral_congr_fun (measurableSet_timeSimplex k 0 t) he,
      integral_sub hE hR]
    rfl
  linarith

/-- Exact finite expansion of G2T.54 on the physical run. The residuals stop at
depth k−1. The final depth-k integral contains the comparison error itself. -/
theorem recordComparisonError_finite_expansion (M : Model d) (n : ℕ)
    (ω : Noise M.toSamplerData n) {t : ℝ} (ht : 0 ≤ t) {f : Point d → ℝ}
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) (k : ℕ) :
    recordComparisonError M n ω t f =
      (∑ i ∈ Finset.range k, comparisonSimplexIntegral M (recordComparisonResidual M n ω) t f i) +
        comparisonSimplexIntegral M (recordComparisonError M n ω) t f k := by
  have ht' : t ∈ Icc 0 t := ⟨ht,le_rfl⟩
  have hE (i : ℕ) := integrableOn_of_measurable_simplex_family
    (ordered_recordComparisonError_regular M n i ht' hf hb) ω
  have hR (i : ℕ) := integrableOn_of_measurable_simplex_family
    (ordered_recordComparisonResidual_regular M n i ht' hf hb) ω
  induction k with
  | zero => simp [comparisonSimplexIntegral_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ, add_assoc, ← comparisonSimplexIntegral_step M n ω ht hf hb k
      (hE k) (hR k) (hE (k+1))]
    exact ih

end NestedSampling
