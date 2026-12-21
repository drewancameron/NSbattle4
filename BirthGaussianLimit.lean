module

public import BirthGaussianComparison

/-! # Gaussian limit of the initial-weighted birth characteristic function -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace NestedSampling
variable {d : ℕ}

/-- A row-average L¹ approximation of the cell variances and convergence of their
deterministic sums imply Gaussian factorization against every bounded initial
multiplier. The multiplier, the increments and the deterministic variances may vary
by row. -/
theorem array_charFun_gaussian_limit (D : SamplerData d) (K : ℕ → ℕ) {H : ℝ}
    (hK : ∀ n, (K n : ℝ) ≤ H * population n)
    (A : ∀ n, Noise D n → ℂ) (hA : ∀ n, Measurable[completedFiltration D n 0] (A n))
    (bA : ∀ n ω, ‖A n ω‖ ≤ 1)
    (X : ∀ n, ℕ → Noise D n → ℝ)
    (hm : ∀ n k, Measurable[completedFiltration D n (k+1)] (X n k))
    {B : ℝ} (hb : ∀ n k ω, |X n k ω| ≤ B)
    (hz : ∀ n k, (runLaw D n)[X n k | completedFiltration D n k] =ᵐ[runLaw D n] 0)
    (v : ℕ → ℕ → ℝ) {C σ₂ : ℝ} (hv : ∀ n k, 0 ≤ v n k) (bv : ∀ n k, v n k ≤ C)
    (hsum : Tendsto (fun n => (∑ k ∈ Finset.range (K n), v n k) / population n) atTop (𝓝 σ₂))
    (hvar : Tendsto (fun n => (∑ k ∈ Finset.range (K n), ∫ ω, |(runLaw D n)[
        X n k * X n k | completedFiltration D n k] ω - v n k| ∂runLaw D n) / population n)
        atTop (𝓝 0)) (u : ℝ) :
    Tendsto (fun n => (∫ ω, A n ω * Complex.exp (((u/Real.sqrt (population n)) *
      ∑ k ∈ Finset.range (K n), X n k ω : ℝ) * Complex.I) ∂runLaw D n) -
      (∫ ω, A n ω ∂runLaw D n) * (Real.exp (-(u^2/2) * σ₂) : ℂ)) atTop (𝓝 0) := by
  let N := population
  let s n := Real.sqrt (N n)
  let t n := u / s n
  let a := u^2/2
  let Δ n := ∑ k ∈ Finset.range (K n), ∫ ω, |(runLaw D n)[X n k * X n k |
    completedFiltration D n k] ω - v n k| ∂runLaw D n
  let V n := (∑ k ∈ Finset.range (K n), v n k) / N n
  let W n := ∫ ω, A n ω * Complex.exp ((t n * ∑ k ∈ Finset.range (K n), X n k ω : ℝ) *
    Complex.I) ∂runLaw D n
  let I n := ∫ ω, A n ω ∂runLaw D n
  have hN (n) : 0 < N n := by dsimp [N,population]; positivity
  have hs (n) : 0 < s n := Real.sqrt_pos.mpr (hN n)
  have hss (n) : (s n)^2 = N n := Real.sq_sqrt (hN n).le
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ht (n) : (t n)^2/2 = a/N n := by
    dsimp only [t,a]
    rw [div_pow, hss]
    ring
  have htop : Tendsto N atTop atTop :=
    tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
  have hroot : Tendsto s atTop atTop := Real.tendsto_sqrt_atTop.comp htop
  let b := |u| * B
  let c := a*C
  let := nonempty_of_isProbabilityMeasure (runLaw D 0)
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb 0 0 (Classical.arbitrary _))
  have hc : 0 ≤ c := mul_nonneg ha ((hv 0 0).trans (bv 0 0))
  have he (n) : |t n| * B = b / s n := by
    dsimp [t,b]
    rw [abs_div, abs_of_pos (hs n)]
    ring
  have hscale (n) : N n * ((b/s n)^3 * Real.exp (b/s n) + (c/N n)^2) =
      (b^3 / s n) * Real.exp (b/s n) + c^2/N n := by
    field_simp [(hs n).ne', (hN n).ne']
    rw [← hss n]
    ring
  have hvlim : Tendsto (fun n => a * (Δ n / N n)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := a)).mul hvar
  have hlim : Tendsto (fun n => H * ((b^3 / s n) * Real.exp (b/s n) + c^2/N n) +
      a * (Δ n / N n)) atTop (𝓝 0) := by
    have h₁ := (hroot.const_div_atTop (b^3)).mul (Real.continuous_exp.continuousAt.tendsto.comp
      (hroot.const_div_atTop b))
    simpa using ((tendsto_const_nhds (x := H)).mul
      (h₁.add (htop.const_div_atTop (c^2)))).add hvlim
  have approx : Tendsto (fun n => ‖W n - I n * (Real.exp (-a * V n) : ℂ)‖) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hlim
    filter_upwards [(htop.const_div_atTop c).eventually_lt_const zero_lt_one] with n hn
    have h := array_charFun_gaussian_error D n (K n) (A n) (hA n) (bA n) (X n)
      (hm n) (hb n) (hz n) (t n) (v n) (hv n) (g := c/N n) (fun k _ => by
        rw [ht, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (bv n k) ha) (hN n).le)
      hn.le
    change ‖W n - I n * (Real.exp (-((t n)^2/2) * ∑ k ∈ Finset.range (K n), v n k) : ℂ)‖ ≤
      K n * ((|t n| * B)^3 * Real.exp (|t n| * B) + (c/N n)^2) +
      ((t n)^2/2) * Δ n at h
    rw [ht, he, show -(a / N n) * ∑ k ∈ Finset.range (K n), v n k = -a * V n by
      dsimp [V]; ring] at h
    apply h.trans
    rw [← hscale, ← mul_assoc, show a/N n * Δ n = a * (Δ n/N n) by ring]
    gcongr
    exact hK n
  have hI (n) : ‖I n‖ ≤ 1 := by simpa using
    (norm_integral_le_of_norm_le_const (μ := runLaw D n) (ae_of_all _ (bA n)))
  have hG : Tendsto (fun n => (Real.exp (-a * V n) : ℂ)) atTop (𝓝 (Real.exp (-a * σ₂) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.mul hsum))
  have hdiff := (tendsto_iff_norm_sub_tendsto_zero.mp hG)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ (by simpa only [Pi.add_apply, add_zero] using approx.add hdiff)
  intro n
  apply (norm_sub_le_norm_sub_add_norm_sub _ (I n * (Real.exp (-a*V n) : ℂ)) _).trans
  rw [← mul_sub, norm_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) (hI n))

/-- A row-average L¹ approximation of the cell variances and convergence of their
deterministic sums imply Gaussian factorization against every bounded initial
multiplier. The multiplier, the tests and the deterministic variances may vary
by row. -/
theorem birth_charFun_gaussian_limit (D : SamplerData d) (K : ℕ → ℕ) {H : ℝ}
    (hK : ∀ n, (K n : ℝ) ≤ H * population n)
    (A : ∀ n, Noise D n → ℂ) (hA : ∀ n, Measurable[completedFiltration D n 0] (A n))
    (bA : ∀ n ω, ‖A n ω‖ ≤ 1)
    (f : ℕ → ℕ → Point d → ℝ) (hf : ∀ n k, Measurable (f n k))
    {B : ℝ} (hb : ∀ n k x, |f n k x| ≤ B)
    (v : ℕ → ℕ → ℝ) {C σ₂ : ℝ} (hv : ∀ n k, 0 ≤ v n k) (bv : ∀ n k, v n k ≤ C)
    (hsum : Tendsto (fun n => (∑ k ∈ Finset.range (K n), v n k) / population n) atTop (𝓝 σ₂))
    (hvar : let X n k := birthInnovation D n k (f n k)
      Tendsto (fun n => (∑ k ∈ Finset.range (K n), ∫ ω, |(runLaw D n)[
        X n k * X n k | completedFiltration D n k] ω - v n k| ∂runLaw D n) / population n)
        atTop (𝓝 0)) (u : ℝ) :
    let X n k := birthInnovation D n k (f n k)
    Tendsto (fun n => (∫ ω, A n ω * Complex.exp (((u/Real.sqrt (population n)) *
      ∑ k ∈ Finset.range (K n), X n k ω : ℝ) * Complex.I) ∂runLaw D n) -
      (∫ ω, A n ω ∂runLaw D n) * (Real.exp (-(u^2/2) * σ₂) : ℂ)) atTop (𝓝 0) :=
  array_charFun_gaussian_limit D K hK A hA bA (fun n k => birthInnovation D n k (f n k))
    (fun n k => measurable_birthInnovation_completed D n k _ (hf n k) ⟨B,hb n k⟩)
    (fun n k => abs_birthInnovation_le D n k _ (hb n k))
    (fun n k => condExp_birthInnovation_completed D n k _ (hf n k) ⟨B,hb n k⟩)
    v hv bv hsum hvar u

end NestedSampling
