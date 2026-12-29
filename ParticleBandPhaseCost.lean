module

public import ParticleBandPhasePath
import ParticleBandPhaseTaylor

/-! # Drift and variation of the phase process on a rare band

The increments are bounded, conditionally centred given the deletion history
and tested at arguments of order `1 / sqrt (N a)`, where `N a` is the expected
count. The conditional second moments approximate deterministic proxies of
order `a` in summed mean absolute error relative to `N a`, and the summed first
absolute moments are of order `N a`. Then the conditional drift of
`bandPhasePath` over `N J` events vanishes and its expected variation is
negligible relative to `sqrt N`.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ}

private theorem cost_drift_row (D : SamplerData d) (J n : ℕ) {a : ℝ}
    (P : Noise D n → ℂ) (hP : Measurable[completedFiltration D n 0] P)
    (bP : ∀ ω, ‖P ω‖ ≤ 1)
    (X : ℕ → Noise D n → ℝ) (hX : ∀ i, Measurable[completedFiltration D n (i+1)] (X i))
    {B : ℝ} (hB : 0 ≤ B) (bX : ∀ i ω, |X i ω| ≤ B)
    (hz : ∀ i, (runLaw D n)[X i | deletionSigma D n i] =ᵐ[runLaw D n] 0)
    (t b : ℕ → ℝ) {C U : ℝ} (hC : 0 ≤ C) (hU : 0 ≤ U)
    (ht : ∀ i, |t i| ≤ C / sqrt (population n * a))
    (hb : ∀ i, 0 ≤ b i) (hb' : ∀ i < completed n J, b i ≤ U * a)
    (ha : 0 < a)
    (hs : C / sqrt (population n * a) * B ≤ 1)
    (hsmall : (C / sqrt (population n * a))^2 * (U * a) ≤ 1) :
    meshDrift D n (completed n J) (bandPhasePath D n (completed n J) P X t b) ≤
      4 * C^2 * ((∑ i ∈ Finset.range (completed n J), ∫ ω,
        |(runLaw D n)[X i * X i | deletionSigma D n i] ω - b i| ∂runLaw D n) /
          (population n * a) +
        (J : ℝ) * U * (C / sqrt (population n * a) * B +
          (C / sqrt (population n * a))^2 * (U * a))) := by
  have hN : 0 < population n := by unfold population; positivity
  have hN' := hN.ne'
  have ha' := ha.ne'
  have hx : 0 < population n * a := mul_pos hN ha
  have hUa : 0 ≤ U * a := mul_nonneg hU ha.le
  have hs2 : (C / sqrt (population n * a))^2 = C^2 / (population n * a) := by
    rw [div_pow, sq_sqrt hx.le]
  have hs0 : 0 ≤ C / sqrt (population n * a) := div_nonneg hC (sqrt_nonneg _)
  have hq0 : 0 ≤ C / sqrt (population n * a) * B +
      (C / sqrt (population n * a))^2 * (U * a) :=
    add_nonneg (mul_nonneg hs0 hB) (mul_nonneg (sq_nonneg _) hUa)
  have hK : ((completed n J : ℕ) : ℝ) ≤ population n * J := by
    unfold completed
    exact Nat.floor_le (mul_nonneg hN.le (Nat.cast_nonneg _))
  set s := C / sqrt (population n * a) with hsdef
  set q := s * B + s^2 * (U * a) with hq
  refine (bandPhasePath_drift hP bP hX hb).trans ?_
  have hstep : ∀ i ∈ Finset.range (completed n J), (∫ ω,
      ‖(runLaw D n)[fun y => Complex.exp ((t i * X i y : ℝ) * Complex.I) |
        deletionSigma D n i] ω - (Real.exp (-(t i ^ 2 / 2) * b i) : ℂ)‖ ∂runLaw D n) ≤
      4 * s^2 * (∫ ω, |(runLaw D n)[X i * X i | deletionSigma D n i] ω - b i| ∂runLaw D n) +
        4 * s^2 * q * (U * a) := by
    intro i hi
    have hi' := hb' i (Finset.mem_range.mp hi)
    have hm : deletionSigma D n i ≤ (inferInstance : MeasurableSpace (Noise D n)) :=
      (deletionSigma_le_completed_succ D n i).trans ((completedFiltration D n).le _)
    have hsb : s^2 * b i ≤ s^2 * (U * a) := mul_le_mul_of_nonneg_left hi' (sq_nonneg _)
    have h := band_phase_step (μ := runLaw D n) hm
      ((hX i).mono ((completedFiltration D n).le _) le_rfl) hB (bX i) (hz i) (ht i) hs
      (hb i) (hsb.trans hsmall)
    refine h.trans ?_
    have h₀ : s * B + s^2 * b i ≤ q := by rw [hq]; linarith
    have h₁ : (s * B + s^2 * b i) * b i ≤ q * (U * a) := mul_le_mul h₀ hi' (hb i) hq0
    have h₂ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 4 * s^2)
    linarith
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum]
  have h₃ : ((completed n J : ℕ) : ℝ) * (4 * s^2 * q * (U * a)) ≤
      population n * J * (4 * s^2 * q * (U * a)) :=
    mul_le_mul_of_nonneg_right hK (mul_nonneg (mul_nonneg (by positivity) hq0) hUa)
  refine (add_le_add le_rfl h₃).trans_eq ?_
  rw [hs2]
  field_simp

private theorem cost_variation_row (D : SamplerData d) (J n : ℕ) {a : ℝ}
    (P : Noise D n → ℂ) (bP : ∀ ω, ‖P ω‖ ≤ 1)
    (X : ℕ → Noise D n → ℝ) (hX : ∀ i, Measurable[completedFiltration D n (i+1)] (X i))
    {B : ℝ} (bX : ∀ i ω, |X i ω| ≤ B)
    (t b : ℕ → ℝ) {C U A : ℝ} (hC : 0 ≤ C) (hU : 0 ≤ U)
    (ht : ∀ i, |t i| ≤ C / sqrt (population n * a))
    (hb : ∀ i, 0 ≤ b i) (hb' : ∀ i < completed n J, b i ≤ U * a)
    (ha : 0 < a)
    (hA : (∑ i ∈ Finset.range (completed n J), ∫ ω, |X i ω| ∂runLaw D n) ≤
      A * (population n * a)) :
    meshVariation D n (completed n J) (bandPhasePath D n (completed n J) P X t b) /
        sqrt (population n) ≤
      C * A * sqrt a + (J : ℝ) * C^2 * U / 2 / sqrt (population n) := by
  have hN : 0 < population n := by unfold population; positivity
  have hN' := hN.ne'
  have ha' := ha.ne'
  have hx : 0 < population n * a := mul_pos hN ha
  have hUa : 0 ≤ U * a := mul_nonneg hU ha.le
  have hR : 0 < sqrt (population n) := sqrt_pos.mpr hN
  have hs2 : (C / sqrt (population n * a))^2 = C^2 / (population n * a) := by
    rw [div_pow, sq_sqrt hx.le]
  have hs0 : 0 ≤ C / sqrt (population n * a) := div_nonneg hC (sqrt_nonneg _)
  have h₃ : C / sqrt (population n * a) * (A * (population n * a)) =
      C * A * sqrt (population n * a) := by
    rw [show C / sqrt (population n * a) * (A * (population n * a)) =
      C * A * ((population n * a) / sqrt (population n * a)) by ring, div_sqrt]
  have hK : ((completed n J : ℕ) : ℝ) ≤ population n * J := by
    unfold completed
    exact Nat.floor_le (mul_nonneg hN.le (Nat.cast_nonneg _))
  set s := C / sqrt (population n * a) with hsdef
  have h₄ : population n * J * (s^2 / 2 * (U * a)) = (J : ℝ) * C^2 * U / 2 := by
    rw [hs2]
    field_simp
  have iX : ∀ i, Integrable (X i) (runLaw D n) := fun i =>
    .of_bound ((hX i).mono ((completedFiltration D n).le _) le_rfl).aestronglyMeasurable B
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact bX i ω)
  have hstep : ∀ i ∈ Finset.range (completed n J),
      |t i| * (∫ ω, |X i ω| ∂runLaw D n) + t i ^ 2 / 2 * b i ≤
        s * (∫ ω, |X i ω| ∂runLaw D n) + s^2 / 2 * (U * a) := by
    intro i hi
    have ht2 : t i ^ 2 ≤ s^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (ht i) 2
    exact add_le_add
      (mul_le_mul_of_nonneg_right (ht i) (integral_nonneg fun _ => abs_nonneg _))
      (mul_le_mul (by linarith) (hb' i (Finset.mem_range.mp hi)) (hb i) (by positivity))
  have hV := (bandPhasePath_variation (K := completed n J) (P := P) (t := t) bP iX hb).trans
    (Finset.sum_le_sum hstep)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum] at hV
  have h₁ : s * (∑ i ∈ Finset.range (completed n J), ∫ ω, |X i ω| ∂runLaw D n) ≤
      s * (A * (population n * a)) := mul_le_mul_of_nonneg_left hA hs0
  have h₂ : ((completed n J : ℕ) : ℝ) * (s^2 / 2 * (U * a)) ≤
      population n * J * (s^2 / 2 * (U * a)) :=
    mul_le_mul_of_nonneg_right hK (mul_nonneg (by positivity) hUa)
  rw [div_le_iff₀ hR]
  refine (hV.trans (add_le_add h₁ h₂)).trans_eq ?_
  rw [h₃, h₄, sqrt_mul hN.le, add_mul, div_mul_cancel₀ _ hR.ne']
  ring

/-- The conditional drift of the phase process over `N J` events tends to zero
and its expected variation is negligible relative to `sqrt N`. The arguments are
at most `C / sqrt (N a)`, the proxies are at most `U a`, the conditional second
moments match the proxies in summed mean absolute error relative to `N a`, and
the summed first absolute moments are of order `N a`. -/
theorem band_phase_cost (D : SamplerData d) (J : ℕ) {a : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 0))
    (hna : Tendsto (fun n => population n * a n) atTop atTop)
    (P : ∀ n, Noise D n → ℂ) (hP : ∀ n, Measurable[completedFiltration D n 0] (P n))
    (bP : ∀ n ω, ‖P n ω‖ ≤ 1)
    (X : ∀ n, ℕ → Noise D n → ℝ)
    (hX : ∀ n i, Measurable[completedFiltration D n (i+1)] (X n i))
    {B : ℝ} (hB : 0 ≤ B) (bX : ∀ n i ω, |X n i ω| ≤ B)
    (hz : ∀ n i, (runLaw D n)[X n i | deletionSigma D n i] =ᵐ[runLaw D n] 0)
    (t b : ℕ → ℕ → ℝ) {C U : ℝ} (hC : 0 ≤ C) (hU : 0 ≤ U)
    (ht : ∀ n i, |t n i| ≤ C / sqrt (population n * a n))
    (hb : ∀ n i, 0 ≤ b n i) (hb' : ∀ n, ∀ i < completed n J, b n i ≤ U * a n)
    (hv : Tendsto (fun n => (∑ i ∈ Finset.range (completed n J), ∫ ω,
      |(runLaw D n)[X n i * X n i | deletionSigma D n i] ω - b n i| ∂runLaw D n) /
        (population n * a n)) atTop (𝓝 0))
    (hA : ∃ A : ℝ, ∀ᶠ n in atTop, (∑ i ∈ Finset.range (completed n J),
      ∫ ω, |X n i ω| ∂runLaw D n) ≤ A * (population n * a n)) :
    Tendsto (fun n => meshDrift D n (completed n J)
      (bandPhasePath D n (completed n J) (P n) (X n) (t n) (b n))) atTop (𝓝 0) ∧
    Tendsto (fun n => meshVariation D n (completed n J)
      (bandPhasePath D n (completed n J) (P n) (X n) (t n) (b n)) /
        sqrt (population n)) atTop (𝓝 0) := by
  have hs : Tendsto (fun n => C / sqrt (population n * a n)) atTop (𝓝 0) :=
    (tendsto_sqrt_atTop.comp hna).const_div_atTop _
  have hUa : Tendsto (fun n => U * a n) atTop (𝓝 0) := by
    have h := ha.const_mul U
    rwa [mul_zero] at h
  have hsB : Tendsto (fun n => C / sqrt (population n * a n) * B) atTop (𝓝 0) := by
    have h := hs.mul_const B
    rwa [zero_mul] at h
  have hsm : Tendsto (fun n => (C / sqrt (population n * a n))^2 * (U * a n))
      atTop (𝓝 0) := by
    have h := (hs.pow 2).mul hUa
    rwa [mul_zero] at h
  have hpos := hna.eventually_gt_atTop 0
  constructor
  · have hlim := (hv.add ((hsB.add hsm).const_mul ((J : ℝ) * U))).const_mul (4 * C^2)
    simp only [add_zero, mul_zero] at hlim
    refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_ hlim
    · unfold meshDrift
      exact Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _
    · filter_upwards [hpos, hsB.eventually_le_const zero_lt_one,
        hsm.eventually_le_const zero_lt_one] with n hn h₁ h₂
      exact cost_drift_row D J n (P n) (hP n) (bP n) (X n) (hX n) hB (bX n) (hz n)
        (t n) (b n) hC hU (ht n) (hb n) (hb' n)
        (pos_of_mul_pos_right hn (by unfold population; positivity)) h₁ h₂
  · obtain ⟨A, hA⟩ := hA
    have hsq : Tendsto (fun n => sqrt (a n)) atTop (𝓝 0) := by
      have h := ha.sqrt
      rwa [sqrt_zero] at h
    have hpop : Tendsto (fun n : ℕ => sqrt (population n)) atTop atTop := by
      refine tendsto_sqrt_atTop.comp ?_
      unfold population
      exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hlim := (hsq.const_mul (C * A)).add
      (hpop.const_div_atTop ((J : ℝ) * C^2 * U / 2))
    simp only [mul_zero, add_zero] at hlim
    refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_ hlim
    · unfold meshVariation
      exact div_nonneg
        (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _)
        (sqrt_nonneg _)
    · filter_upwards [hpos, hA] with n hn hAn
      exact cost_variation_row D J n (P n) (bP n) (X n) (hX n) (bX n) (t n) (b n) hC hU
        (ht n) (hb n) (hb' n)
        (pos_of_mul_pos_right hn (by unfold population; positivity)) hAn

end ParticleReview.Shrinking
