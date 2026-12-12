module

public import CutoffCell
public import SimplexL2

/-! # Prior L² width of the Metropolis cutoff cell (G3.17) -/

@[expose] public section

noncomputable section
open MeasureTheory Set
namespace NestedSampling
variable {d : ℕ}

/-- Summing the first k powers of I + K₁ on a measurable test in [0,1]
gives a prior L² envelope controlled by the square root of its prior mean. -/
theorem lpNorm_sum_iterate_attemptEnvelope_le (M : Model d) (k : ℕ)
    {A : Point d → ℝ} (hm : Measurable A) (hA : ∀ x, A x ∈ Icc 0 1) {δ : ℝ}
    (hmean : (∫ x, A x ∂M.prior) ≤ δ) :
    let S (x : Point d) := ∑ i ∈ Finset.range k, ((attemptEnvelope M)^[i] A) x
    MemLp S 2 M.prior ∧ lpNorm S 2 M.prior ≤ (2^k - 1) * Real.sqrt δ := by
  let E (i : ℕ) := (attemptEnvelope M)^[i] A
  let S (x : Point d) := ∑ i ∈ Finset.range k, E i x
  let c : ℝ := 2^k - 1
  have hgeom : ∑ i ∈ Finset.range k, (2:ℝ)^i = c := by
    simpa only [show (2:ℝ)-1=1 by norm_num,mul_one,c] using geom_sum_mul (2:ℝ) k
  have hApos : 0 ≤ A := fun x => (hA x).1
  have hAb (x) : |A x| ≤ 1 := (abs_of_nonneg (hA x).1).trans_le (hA x).2
  have hE (i) := iterate_attemptEnvelope_properties M i hm hApos hAb
  have hSm : Measurable S := Finset.measurable_fun_sum _ fun i _ => (hE i).1
  have hSpos (x) : 0 ≤ S x := Finset.sum_nonneg fun i _ => (hE i).2.1 x
  have hSb (x) : |S x| ≤ c := by
    rw [abs_of_nonneg (hSpos x), ← hgeom]
    exact Finset.sum_le_sum fun i _ => (le_abs_self _).trans (by simpa using (hE i).2.2 x)
  have hmem : MemLp S 2 M.prior := .of_bound hSm.aestronglyMeasurable c (ae_of_all _ hSb)
  have hI : (∫ x, S x ∂M.prior) = c * ∫ x, A x ∂M.prior := by
    rw [← hgeom,Finset.sum_mul]
    exact (integral_finsetSum _ (fun i _ => Integrable.of_bound (hE i).1.aestronglyMeasurable _
      (ae_of_all _ ((hE i).2.2)))).trans (Finset.sum_congr rfl fun i _ =>
        integral_iterate_attemptEnvelope M i hm hApos hAb)
  have hc : 0 ≤ c := (abs_nonneg _).trans (hSb 0)
  have hδ : 0 ≤ δ := (integral_nonneg hApos).trans hmean
  have hsquare : (lpNorm S 2 M.prior)^2 ≤ (c * Real.sqrt δ)^2 := calc
    _ = ∫ x, (S x)^2 ∂M.prior := lpNorm_two_sq_eq_integral_sq _ hSm
    _ ≤ ∫ x, c * S x ∂M.prior := integral_mono hmem.integrable_sq
      ((hmem.integrable (by norm_num)).const_mul c) fun x => by
        rw [sq]
        exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hSb x)) (hSpos x)
    _ = c * (c * ∫ x, A x ∂M.prior) := by rw [integral_const_mul,hI]
    _ ≤ c * (c * δ) := by gcongr
    _ = (c * Real.sqrt δ)^2 := by rw [mul_pow,Real.sq_sqrt hδ]; ring
  exact ⟨hmem, (sq_le_sq₀ lpNorm_nonneg (mul_nonneg hc (Real.sqrt_nonneg _))).mp hsquare⟩

/-- G3.17 for the accepted mass of the half-open strip [l,u), including
cells touching zero or one, coincident endpoints, and zero attempts. -/
theorem lpNorm_massCellEnvelope_le (M : Model d) (k : ℕ) {l u : ℝ}
    (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u ≤ 1) :
    let S (x : Point d) := ∑ i ∈ Finset.range k, ((attemptEnvelope M)^[i] (massCellAcceptance M l u)) x
    MemLp S 2 M.prior ∧ lpNorm S 2 M.prior ≤ (2^k - 1) * Real.sqrt (u - l) :=
  lpNorm_sum_iterate_attemptEnvelope_le M k (massCellAcceptance_properties M l u).1
    (massCellAcceptance_properties M l u).2 (integral_massCellAcceptance_le M hl hlu hu)

end NestedSampling
