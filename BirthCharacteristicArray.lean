module

public import BirthCharacteristic

/-! # Gaussian comparison for a finite row of birth innovations -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
namespace NestedSampling
variable {d : ℕ}

/-- Quadratic comparison for bounded martingale differences on one row,
with any bounded statistic of the initial cloud. -/
theorem array_charFun_product_error (D : SamplerData d) (n K : ℕ)
    (A : Noise D n → ℂ) (hA : Measurable[completedFiltration D n 0] A) (bA : ∀ ω, ‖A ω‖ ≤ 1)
    (X : ℕ → Noise D n → ℝ) (hm : ∀ k, Measurable[completedFiltration D n (k+1)] (X k))
    {B : ℝ} (hb : ∀ k ω, |X k ω| ≤ B)
    (hz : ∀ k, (runLaw D n)[X k | completedFiltration D n k] =ᵐ[runLaw D n] 0) (u : ℝ) (z : ℕ → ℂ) (bz : ∀ k, ‖z k‖ ≤ 1) :
    let μ := runLaw D n
    let F := completedFiltration D n
    ‖(∫ ω, A ω * Complex.exp ((u * ∑ k ∈ Finset.range K, X k ω : ℝ) * Complex.I) ∂μ) -
      (∫ ω, A ω ∂μ) * ∏ k ∈ Finset.range K, z k‖ ≤
      K * ((|u| * B)^3 * Real.exp (|u| * B)) +
      ∑ k ∈ Finset.range K, ∫ ω,
        ‖(1 - (u^2/2 : ℝ) * (μ[X k * X k | F k] ω : ℂ)) - z k‖ ∂μ := by
  intro μ F
  let Y (k : ℕ) (ω : Noise D n) := Complex.exp ((u * X k ω : ℝ) * Complex.I)
  have hY (k) : Measurable[F (k+1)] (Y k) := Complex.continuous_exp.measurable.comp
    ((Complex.continuous_ofReal.measurable.comp
      ((hm k).const_mul u)).mul_const _)
  have bY (k ω) : ‖Y k ω‖ ≤ 1 := (Complex.norm_exp_ofReal_mul_I _).le
  have he (ω : Noise D n) :
      Complex.exp ((u * ∑ k ∈ Finset.range K, X k ω : ℝ) * Complex.I) =
      ∏ k ∈ Finset.range K, Y k ω := by
    simp only [Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum, Y]
  simp_rw [he]
  apply (integral_adapted_prod_sub_prod_le F A hA bA Y hY bY z bz K).trans
  let c := (|u| * B)^3 * Real.exp (|u| * B)
  have bound (k) :
      (∫ ω, ‖μ[Y k | F k] ω - z k‖ ∂μ) ≤ c +
        ∫ ω, ‖(1 - (u^2/2 : ℝ) * (μ[X k * X k | F k] ω : ℂ)) - z k‖ ∂μ := by
    let V := μ[X k * X k | F k]
    let P (x : Noise D n) : ℂ := 1 - (u^2/2 : ℝ) * (V x : ℂ)
    have iV : Integrable V μ := integrable_condExp
    have iP : Integrable P μ := (integrable_const _).sub ((Complex.ofRealCLM.integrable_comp iV).const_mul _)
    have iR : Integrable (fun ω => ‖P ω - z k‖) μ := (iP.sub (integrable_const (z k))).norm
    change _ ≤ c + ∫ ω, ‖P ω - z k‖ ∂μ
    have he' : (∫ ω, c + ‖P ω - z k‖ ∂μ) = c + ∫ ω, ‖P ω - z k‖ ∂μ := by
      rw [integral_add (integrable_const _) iR, integral_const, probReal_univ, one_smul]
    rw [← he']
    apply integral_mono_ae ((integrable_condExp (f := Y k) (m := F k) (μ := μ)).sub (integrable_const _)).norm
      ((integrable_const _).add iR)
    filter_upwards [conditional_charFun_quadratic (F.le k)
      ((hm k).mono (F.le _) le_rfl) (hb k) (hz k) u] with ω hω
    exact (norm_sub_le_norm_sub_add_norm_sub _ (P ω) _).trans (add_le_add hω (le_refl _))
  exact (Finset.sum_le_sum fun k _ => bound k).trans_eq (by simp [Finset.sum_add_distrib, c])

/-- Finite-row comparison for a sequence of bounded birth tests and a complex
initial-cloud statistic. Each test can depend on its deterministic event index.
The quadratic terms use the actual completed-filtration bracket. -/
theorem birth_charFun_product_error (D : SamplerData d) (n K : ℕ)
    (A : Noise D n → ℂ) (hA : Measurable[completedFiltration D n 0] A) (bA : ∀ ω, ‖A ω‖ ≤ 1)
    (f : ℕ → Point d → ℝ) (hf : ∀ k, Measurable (f k))
    {B : ℝ} (hb : ∀ k x, |f k x| ≤ B) (u : ℝ) (z : ℕ → ℂ) (bz : ∀ k, ‖z k‖ ≤ 1) :
    let μ := runLaw D n
    let X (k : ℕ) := birthInnovation D n k (f k)
    let F := completedFiltration D n
    ‖(∫ ω, A ω * Complex.exp ((u * ∑ k ∈ Finset.range K, X k ω : ℝ) * Complex.I) ∂μ) -
      (∫ ω, A ω ∂μ) * ∏ k ∈ Finset.range K, z k‖ ≤
      K * ((|u| * (2*B))^3 * Real.exp (|u| * (2*B))) +
      ∑ k ∈ Finset.range K, ∫ ω,
        ‖(1 - (u^2/2 : ℝ) * (μ[X k * X k | F k] ω : ℂ)) - z k‖ ∂μ :=
  array_charFun_product_error D n K A hA bA (fun k => birthInnovation D n k (f k))
    (fun k => measurable_birthInnovation_completed D n k _ (hf k) ⟨B,hb k⟩)
    (fun k => abs_birthInnovation_le D n k _ (hb k))
    (fun k => condExp_birthInnovation_completed D n k _ (hf k) ⟨B,hb k⟩) u z bz

end NestedSampling
