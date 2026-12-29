module

public import ParticleLateRatioApprox

/-! # Transfer of actual bias and variance across a row L² approximation -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking

theorem transfer_second_moments {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X Y : ∀ n, Ω n → ℝ} {V : ℝ}
    (hx : ∀ n, Measurable (X n)) (hy : ∀ n, Measurable (Y n))
    (mx : ∀ n, MemLp (X n) 2 (μ n)) (my : ∀ n, MemLp (Y n) 2 (μ n))
    (hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, lpNorm (X n - Y n) 2 (μ n) ≤ ε)
    (hb : Tendsto (fun n => ∫ ω, Y n ω ∂μ n) atTop (𝓝 0))
    (hv : Tendsto (fun n => variance (Y n) (μ n)) atTop (𝓝 V)) :
    Tendsto (fun n => ∫ ω, X n ω ∂μ n) atTop (𝓝 0) ∧
    Tendsto (fun n => variance (X n) (μ n)) atTop (𝓝 V) := by
  have hb' : Tendsto (fun n => ∫ ω, X n ω ∂μ n) atTop (𝓝 0) := by
    apply late_limit (fun _ => hb) tendsto_const_nhds
    intro ε hε
    apply Eventually.of_forall
    intro _
    filter_upwards [hc ε hε] with n hn
    rw [dist_eq_norm,← integral_sub ((mx n).integrable (by norm_num))
      ((my n).integrable (by norm_num))]
    exact (norm_integral_le_integral_norm _).trans
      ((late_integral_norm_le ((mx n).sub (my n))).trans hn)
  have hsq : Tendsto (fun n => lpNorm (Y n) 2 (μ n)) atTop (𝓝 (Real.sqrt V)) := by
    have ht := (hv.add (hb.pow 2)).sqrt
    norm_num at ht
    refine ht.congr fun n => ?_
    rw [variance_eq_sub (my n),sub_add_cancel,← Real.sqrt_sq (lpNorm_nonneg (f := Y n) (μ := μ n)
      (p := 2)),lpNorm_two_sq_eq_integral_sq _ (hy n)]
    rfl
  have hsq' : Tendsto (fun n => lpNorm (X n) 2 (μ n)) atTop (𝓝 (Real.sqrt V)) := by
    apply late_limit (fun _ => hsq) tendsto_const_nhds
    intro ε hε
    apply Eventually.of_forall
    intro _
    filter_upwards [hc ε hε] with n hn
    rw [Real.dist_eq,abs_le]
    constructor
    · linarith only [lpNorm_le_lpNorm_add_lpNorm_sub (f := Y n) (mx n) (by norm_num),hn]
    · linarith only [lpNorm_le_lpNorm_add_lpNorm_sub' (f := X n) (my n) (by norm_num),hn]
  have hu := (hsq'.pow 2).sub (hb'.pow 2)
  rw [Real.sq_sqrt (ge_of_tendsto' hv (fun _ => variance_nonneg ..)),
    zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero] at hu
  refine ⟨hb',hu.congr fun n => ?_⟩
  rw [variance_eq_sub (mx n),lpNorm_two_sq_eq_integral_sq _ (hx n)]
  rfl

end ParticleReview.Shrinking
