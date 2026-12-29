module

public import BirthCharacteristic

/-! # Characteristic functions with a varying row law and clock

G2T.19–21, finite-dimensional martingale step. The quadratic expansion
and adapted product comparison use an arbitrary filtered probability
space. This extends the comparison in BirthGaussianLimit to the paired
row and its pre-seed filtration. The number of terms K and population N
need only satisfy K ≤ H N and N → ∞. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology NestedSampling
namespace ParticleReview.Batch

/-- Quadratic comparison for bounded martingale differences on one row,
with any bounded statistic of the initial cloud. -/
private theorem array_charFun_product_error {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (K : ℕ)
    (A : Ω → ℂ) (hA : Measurable[F 0] A) (bA : ∀ ω, ‖A ω‖ ≤ 1)
    (X : ℕ → Ω → ℝ) (hm : ∀ k, Measurable[F (k+1)] (X k))
    {B : ℝ} (hb : ∀ k ω, |X k ω| ≤ B)
    (hz : ∀ k, μ[X k | F k] =ᵐ[μ] 0) (u : ℝ) (z : ℕ → ℂ) (bz : ∀ k, ‖z k‖ ≤ 1) :
    ‖(∫ ω, A ω * Complex.exp ((u * ∑ k ∈ Finset.range K, X k ω : ℝ) * Complex.I) ∂μ) -
      (∫ ω, A ω ∂μ) * ∏ k ∈ Finset.range K, z k‖ ≤
      K * ((|u| * B)^3 * Real.exp (|u| * B)) +
      ∑ k ∈ Finset.range K, ∫ ω,
        ‖(1 - (u^2/2 : ℝ) * (μ[X k * X k | F k] ω : ℂ)) - z k‖ ∂μ := by
  let Y (k : ℕ) (ω : Ω) := Complex.exp ((u * X k ω : ℝ) * Complex.I)
  have hY (k) : Measurable[F (k+1)] (Y k) := Complex.continuous_exp.measurable.comp
    ((Complex.continuous_ofReal.measurable.comp
      ((hm k).const_mul u)).mul_const _)
  have bY (k ω) : ‖Y k ω‖ ≤ 1 := (Complex.norm_exp_ofReal_mul_I _).le
  have he (ω : Ω) :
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
    let P (x : Ω) : ℂ := 1 - (u^2/2 : ℝ) * (V x : ℂ)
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

/-- The joint characteristic function with any bounded initial multiplier is
estimated against a centred Gaussian of variance given by the sum of the
comparison cell variances. The bracket discrepancy uses the cellwise L¹ error. -/
private theorem array_charFun_gaussian_error {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (K : ℕ)
    (A : Ω → ℂ) (hA : Measurable[F 0] A) (bA : ∀ ω, ‖A ω‖ ≤ 1)
    (X : ℕ → Ω → ℝ) (hm : ∀ k, Measurable[F (k+1)] (X k))
    {B : ℝ} (hb : ∀ k ω, |X k ω| ≤ B)
    (hz : ∀ k, μ[X k | F k] =ᵐ[μ] 0) (u : ℝ) (v : ℕ → ℝ) (hv : ∀ k, 0 ≤ v k)
    {g : ℝ} (hg : ∀ k < K, (u^2/2) * v k ≤ g) (hg' : g ≤ 1) :
    ‖(∫ ω, A ω * Complex.exp ((u * ∑ k ∈ Finset.range K, X k ω : ℝ) * Complex.I) ∂μ) -
      (∫ ω, A ω ∂μ) * (Real.exp (-(u^2/2) * ∑ k ∈ Finset.range K, v k) : ℂ)‖ ≤
      K * ((|u| * B)^3 * Real.exp (|u| * B) + g^2) +
      (u^2/2) * ∑ k ∈ Finset.range K, ∫ ω, |μ[X k * X k | F k] ω - v k| ∂μ := by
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
  apply (array_charFun_product_error μ F K A hA bA X hm hb hz u z bz).trans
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
    rw [← integral_const_mul, ← show (∫ _ : Ω, g^2 ∂μ) = g^2 by simp,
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

/-- A row-average L¹ approximation of the cell variances and convergence of their
deterministic sums imply Gaussian factorization against every bounded initial
multiplier. The multiplier, the increments and the deterministic variances may vary
by row. -/
theorem array_charFun_gaussian_limit {Ω : ℕ → Type*} [mΩ : ∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (F : ∀ n, Filtration ℕ (mΩ n)) (N : ℕ → ℝ) (hN : ∀ n, 0 < N n)
    (htop : Tendsto N atTop atTop) (K : ℕ → ℕ) {H : ℝ}
    (hK : ∀ n, (K n : ℝ) ≤ H * N n)
    (A : ∀ n, Ω n → ℂ) (hA : ∀ n, Measurable[F n 0] (A n))
    (bA : ∀ n ω, ‖A n ω‖ ≤ 1)
    (X : ∀ n, ℕ → Ω n → ℝ)
    (hm : ∀ n k, Measurable[F n (k+1)] (X n k))
    {B : ℝ} (hb : ∀ n k ω, |X n k ω| ≤ B)
    (hz : ∀ n k, (μ n)[X n k | F n k] =ᵐ[μ n] 0)
    (v : ℕ → ℕ → ℝ) {C σ₂ : ℝ} (hv : ∀ n k, 0 ≤ v n k) (bv : ∀ n k, v n k ≤ C)
    (hsum : Tendsto (fun n => (∑ k ∈ Finset.range (K n), v n k) / N n) atTop (𝓝 σ₂))
    (hvar : Tendsto (fun n => (∑ k ∈ Finset.range (K n), ∫ ω, |(μ n)[
        X n k * X n k | F n k] ω - v n k| ∂μ n) / N n)
        atTop (𝓝 0)) (u : ℝ) :
    Tendsto (fun n => (∫ ω, A n ω * Complex.exp (((u/Real.sqrt (N n)) *
      ∑ k ∈ Finset.range (K n), X n k ω : ℝ) * Complex.I) ∂μ n) -
      (∫ ω, A n ω ∂μ n) * (Real.exp (-(u^2/2) * σ₂) : ℂ)) atTop (𝓝 0) := by
  let s n := Real.sqrt (N n)
  let t n := u / s n
  let a := u^2/2
  let Δ n := ∑ k ∈ Finset.range (K n), ∫ ω, |(μ n)[X n k * X n k |
    F n k] ω - v n k| ∂μ n
  let V n := (∑ k ∈ Finset.range (K n), v n k) / N n
  let W n := ∫ ω, A n ω * Complex.exp ((t n * ∑ k ∈ Finset.range (K n), X n k ω : ℝ) *
    Complex.I) ∂μ n
  let I n := ∫ ω, A n ω ∂μ n
  have hs (n) : 0 < s n := Real.sqrt_pos.mpr (hN n)
  have hss (n) : (s n)^2 = N n := Real.sq_sqrt (hN n).le
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ht (n) : (t n)^2/2 = a/N n := by
    dsimp only [t,a]
    rw [div_pow, hss]
    ring
  have hroot : Tendsto s atTop atTop := Real.tendsto_sqrt_atTop.comp htop
  let b := |u| * B
  let c := a*C
  let := nonempty_of_isProbabilityMeasure (μ 0)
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
    have h := array_charFun_gaussian_error (μ n) (F n) (K n) (A n) (hA n) (bA n) (X n)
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
    (norm_integral_le_of_norm_le_const (μ := μ n) (ae_of_all _ (bA n)))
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

end ParticleReview.Batch
