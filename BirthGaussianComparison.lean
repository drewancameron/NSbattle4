module

public import BirthCharacteristicArray

/-! # Comparison with deterministic Gaussian birth increments -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace NestedSampling
variable {d : ℕ}

/-- The joint characteristic function with any bounded initial multiplier is
estimated against a centred Gaussian of variance given by the sum of the
comparison cell variances. The bracket discrepancy uses the cellwise L¹ error. -/
theorem array_charFun_gaussian_error (D : SamplerData d) (n K : ℕ)
    (A : Noise D n → ℂ) (hA : Measurable[completedFiltration D n 0] A) (bA : ∀ ω, ‖A ω‖ ≤ 1)
    (X : ℕ → Noise D n → ℝ) (hm : ∀ k, Measurable[completedFiltration D n (k+1)] (X k))
    {B : ℝ} (hb : ∀ k ω, |X k ω| ≤ B)
    (hz : ∀ k, (runLaw D n)[X k | completedFiltration D n k] =ᵐ[runLaw D n] 0) (u : ℝ) (v : ℕ → ℝ) (hv : ∀ k, 0 ≤ v k)
    {g : ℝ} (hg : ∀ k < K, (u^2/2) * v k ≤ g) (hg' : g ≤ 1) :
    let μ := runLaw D n
    let F := completedFiltration D n
    ‖(∫ ω, A ω * Complex.exp ((u * ∑ k ∈ Finset.range K, X k ω : ℝ) * Complex.I) ∂μ) -
      (∫ ω, A ω ∂μ) * (Real.exp (-(u^2/2) * ∑ k ∈ Finset.range K, v k) : ℂ)‖ ≤
      K * ((|u| * B)^3 * Real.exp (|u| * B) + g^2) +
      (u^2/2) * ∑ k ∈ Finset.range K, ∫ ω, |μ[X k * X k | F k] ω - v k| ∂μ := by
  intro μ F
  let c := u^2/2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let z (k : ℕ) : ℂ := Real.exp (-c * v k)
  have bz (k) : ‖z k‖ ≤ 1 := by
    rw [show ‖z k‖ = Real.exp (-c*v k) from Complex.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (hv k))
  have hprod : (Real.exp (-c * ∑ k ∈ Finset.range K, v k) : ℂ) = ∏ k ∈ Finset.range K, z k := by
    simp only [Finset.mul_sum, Real.exp_sum, Complex.ofReal_prod, z]
  change ‖_ - _ * (Real.exp (-c * ∑ k ∈ Finset.range K, v k) : ℂ)‖ ≤ _
  rw [hprod]
  apply (array_charFun_product_error D n K A hA bA X hm hb hz u z bz).trans
  let V (k : ℕ) := μ[X k * X k | F k]
  have ecell (k) (hk : k < K) :
      (∫ ω, ‖(1 - (c : ℂ) * (V k ω : ℂ)) - z k‖ ∂μ) ≤
      c * (∫ ω, |V k ω - v k| ∂μ) + g^2 := by
    have hvk := mul_nonneg hc (hv k)
    have hTaylor := Real.abs_exp_sub_one_sub_id_le (x := -(c*v k)) (by
      rw [abs_neg, abs_of_nonneg hvk]; exact (hg k hk).trans hg')
    have hErr : |1 - c*v k - Real.exp (-c*v k)| ≤ g^2 := by
      rw [neg_mul, show 1 - c*v k - Real.exp (-(c*v k)) =
        -(Real.exp (-(c*v k)) - 1 - -(c*v k)) by ring, abs_neg]
      exact hTaylor.trans (by rw [neg_sq]; exact pow_le_pow_left₀ hvk (hg k hk) 2)
    have hi : Integrable (V k) μ := integrable_condExp
    have hi' : Integrable (fun ω => |V k ω - v k|) μ := (hi.sub (integrable_const _)).abs
    have hi'' := hi'.const_mul c
    have hleft : Integrable (fun ω => ‖(1 - (c : ℂ) * (V k ω : ℂ)) - z k‖) μ :=
      (((integrable_const _).sub ((Complex.ofRealCLM.integrable_comp hi).const_mul _)).sub
        (integrable_const _)).norm
    rw [← integral_const_mul, ← show (∫ _ : Noise D n, g^2 ∂μ) = g^2 by simp,
      ← integral_add hi'' (integrable_const _)]
    apply integral_mono hleft (hi''.add (integrable_const _))
    intro ω
    change ‖(1 - (c : ℂ) * (V k ω : ℂ)) - z k‖ ≤ c * |V k ω - v k| + g^2
    have heq : (1 - (c : ℂ) * (V k ω : ℂ)) - z k =
        ((1-c*V k ω-Real.exp (-c*v k) : ℝ) : ℂ) := by simp [z]
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
    have h := abs_sub_le (1-c*V k ω) (1-c*v k) (Real.exp (-c*v k))
    rw [show (1-c*V k ω) - (1-c*v k) = -(c*(V k ω-v k)) by ring,
      abs_neg, abs_mul, abs_of_nonneg hc] at h
    exact h.trans (add_le_add le_rfl hErr)
  have hsum := Finset.sum_le_sum (s := Finset.range K) fun k hk => ecell k (Finset.mem_range.mp hk)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hsum
  change _ + (∑ k ∈ Finset.range K, ∫ ω, ‖(1 - (c : ℂ) * (V k ω : ℂ)) - z k‖ ∂μ) ≤ _
  dsimp only [c, V] at hsum
  grind only

/-- The joint characteristic function with any bounded initial multiplier is
estimated against a centred Gaussian of variance given by the sum of the
comparison cell variances. The bracket discrepancy uses the cellwise L¹ error. -/
theorem birth_charFun_gaussian_error (D : SamplerData d) (n K : ℕ)
    (A : Noise D n → ℂ) (hA : Measurable[completedFiltration D n 0] A) (bA : ∀ ω, ‖A ω‖ ≤ 1)
    (f : ℕ → Point d → ℝ) (hf : ∀ k, Measurable (f k))
    {B : ℝ} (hb : ∀ k x, |f k x| ≤ B) (u : ℝ) (v : ℕ → ℝ) (hv : ∀ k, 0 ≤ v k)
    {g : ℝ} (hg : ∀ k < K, (u^2/2) * v k ≤ g) (hg' : g ≤ 1) :
    let μ := runLaw D n
    let X (k : ℕ) := birthInnovation D n k (f k)
    let F := completedFiltration D n
    ‖(∫ ω, A ω * Complex.exp ((u * ∑ k ∈ Finset.range K, X k ω : ℝ) * Complex.I) ∂μ) -
      (∫ ω, A ω ∂μ) * (Real.exp (-(u^2/2) * ∑ k ∈ Finset.range K, v k) : ℂ)‖ ≤
      K * ((|u| * (2*B))^3 * Real.exp (|u| * (2*B)) + g^2) +
      (u^2/2) * ∑ k ∈ Finset.range K, ∫ ω, |μ[X k * X k | F k] ω - v k| ∂μ :=
  array_charFun_gaussian_error D n K A hA bA (fun k => birthInnovation D n k (f k))
    (fun k => measurable_birthInnovation_completed D n k _ (hf k) ⟨B,hb k⟩)
    (fun k => abs_birthInnovation_le D n k _ (hb k))
    (fun k => condExp_birthInnovation_completed D n k _ (hf k) ⟨B,hb k⟩) u v hv hg hg'

end NestedSampling
