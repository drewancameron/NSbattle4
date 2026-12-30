module

public import ParticleMenuMoments
public import ParticleMenuRatioBound
import all EvidenceReportedMoments
import ParticleFamilyTransfer

/-! # Actual posterior moments at the first strict hit

The denominator in the error bound is the deterministic positive prior
mean. Thus the bound by the two centered totals applies on every stream,
including a missed hit or a zero empirical denominator. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter NestedSampling
open scoped Topology
namespace ParticleReview.AdaptiveRule

variable {d : ℕ} {M : Model d} (A : AdaptiveRule M)
    {δ t B U : ℝ} {f u : Point d → ℝ}

def menuPosteriorScaled (f : Point d → ℝ) (δ : ℝ) (u : Point d → ℝ) (n : ℕ)
    (ω : Noise M.toSamplerData n) : ℝ :=
  Real.sqrt (population n) * (A.zeroPosterior f u n ω (A.zeroIndex f δ n ω) -
    (∫ x, f x * u x ∂M.prior) / (∫ x, f x ∂M.prior))

theorem menuPosteriorScaled_le (h0 : ∀ x, 0 ≤ f x) (bu : ∀ x, |u x| ≤ U)
    (hZ : 0 < ∫ x, f x ∂M.prior) (δ : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    ‖A.menuPosteriorScaled f δ u n ω‖ ≤ (∫ x, f x ∂M.prior)⁻¹ *
      (‖A.zeroScaled f δ (fun x => f x * u x) n ω‖ + U * ‖A.zeroScaled f δ f n ω‖) := by
  have herr := A.zeroPosterior_error h0 bu hZ n ω (A.zeroIndex f δ n ω)
  simp only [menuPosteriorScaled, zeroScaled, zeroObserved, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul_of_nonneg_left herr (Real.sqrt_nonneg (population n))).trans
    (le_of_eq (by ring))

/-- Uniform moments of every positive integer order for the centered ratio. -/
theorem menuPosteriorScaled_moments (hm : ∀ H : ℝ, 0 ≤ H → A.RecordCutMoments H)
    (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) (hb : ∀ x, |f x| ≤ B)
    (hδ : 0 < δ) (ht : 0 < t) (heq : zeroGapCentre M f δ t = 0)
    (hl : ∀ s, 0 ≤ s → s < t → 0 < zeroGapCentre M f δ s)
    (hr : ∀ s, t < s → zeroGapCentre M f δ s < 0)
    (hu : Measurable u) (bu : ∀ x, |u x| ≤ U) (hZ : 0 < ∫ x, f x ∂M.prior)
    (p : ℕ) (hp : 0 < p) :
    ∃ K : ℝ, ∀ n, MemLp (A.menuPosteriorScaled f δ u n) p (runLaw M.toSamplerData n) ∧
      lpNorm (A.menuPosteriorScaled f δ u n) p (runLaw M.toSamplerData n) ≤ K := by
  have hB := (abs_nonneg _).trans (hb 0)
  have hU := (abs_nonneg _).trans (bu 0)
  have hg (x : Point d) : |f x * u x| ≤ B * U := by
    rw [abs_mul]
    exact mul_le_mul (hb x) (bu x) (abs_nonneg _) hB
  obtain ⟨L,hL⟩ := A.menuZeroScaled_moments hm hf h0 hb hδ ht heq hl hr (hf.mul hu) hg p hp
  obtain ⟨K,hK⟩ := A.menuZeroScaled_moments hm hf h0 hb hδ ht heq hl hr hf hb p hp
  let Z := ∫ x, f x ∂M.prior
  have hi : 0 ≤ Z⁻¹ := (inv_pos.mpr hZ).le
  refine ⟨Z⁻¹ * (L + U * K),fun n => ?_⟩
  obtain ⟨hX,hX'⟩ := hL n
  obtain ⟨hY,hY'⟩ := hK n
  have hW := (hX.norm.add (hY.norm.const_smul U)).const_smul Z⁻¹
  have hmeas : Measurable (A.menuPosteriorScaled f δ u n) :=
    ((A.measurable_zeroPosterior_index hf hu (A.zeroIndex f δ)
      (A.measurable_zeroIndex hf δ) n).sub_const _).const_mul _
  have hdom := A.menuPosteriorScaled_le h0 bu hZ δ n
  refine ⟨hW.mono' hmeas.aestronglyMeasurable (ae_of_all _ hdom),
    (lpNorm_mono_real hW hdom).trans ?_⟩
  have hp' : (1:ENNReal) ≤ p := by exact_mod_cast hp
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hi]
  apply mul_le_mul_of_nonneg_left _ hi
  apply (lpNorm_add_le hX.norm hp').trans
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hU,lpNorm_norm hX.aestronglyMeasurable,
    lpNorm_norm hY.aestronglyMeasurable]
  exact add_le_add hX' (mul_le_mul_of_nonneg_left hY' hU)

/-- A possibly degenerate Gaussian limit determines the scaled bias
and the actual scaled variance of the posterior estimate. -/
theorem menuPosterior_bias_variance (hm : ∀ H : ℝ, 0 ≤ H → A.RecordCutMoments H)
    (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) (hb : ∀ x, |f x| ≤ B)
    (hδ : 0 < δ) (ht : 0 < t) (heq : zeroGapCentre M f δ t = 0)
    (hl : ∀ s, 0 ≤ s → s < t → 0 < zeroGapCentre M f δ s)
    (hr : ∀ s, t < s → zeroGapCentre M f δ s < 0)
    (hu : Measurable u) (bu : ∀ x, |u x| ≤ U) (hZ : 0 < ∫ x, f x ∂M.prior)
    {v : ℝ} (hv : 0 ≤ v)
    (hclt : TendstoInDistribution (fun n ω => Real.sqrt (population n) *
      (A.zeroPosterior f u n ω (A.zeroIndex f δ n ω) -
        (∫ x, f x * u x ∂M.prior) / (∫ x, f x ∂M.prior)))
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 v.toNNReal)) :
    Tendsto (fun n => Real.sqrt (population n) *
      ((∫ ω, A.zeroPosterior f u n ω (A.zeroIndex f δ n ω) ∂runLaw M.toSamplerData n) -
        (∫ x, f x * u x ∂M.prior) / (∫ x, f x ∂M.prior))) atTop (𝓝 0) ∧
    Tendsto (fun n => population n * variance
      (fun ω => A.zeroPosterior f u n ω (A.zeroIndex f δ n ω))
      (runLaw M.toSamplerData n)) atTop (𝓝 v) := by
  obtain ⟨K,hK⟩ := A.menuPosteriorScaled_moments hm hf h0 hb hδ ht heq hl hr hu bu hZ 4 (by decide)
  norm_num only [Nat.cast_ofNat] at hK
  have h4 (n) : MemLp (A.menuPosteriorScaled f δ u n) 4 (runLaw M.toSamplerData n) ∧
      (∫ ω, A.menuPosteriorScaled f δ u n ω ^ 4 ∂runLaw M.toSamplerData n) ≤ K^4 := by
    obtain ⟨hX,hn⟩ := hK n
    have hp := integral_nonneg_pow_bound (p := 4) (by decide)
      (fun ω => norm_nonneg (A.menuPosteriorScaled f δ u n ω)) hX.norm
      ((lpNorm_norm hX.aestronglyMeasurable _).le.trans hn)
    exact ⟨hX,by simpa only [Real.norm_eq_abs,Even.pow_abs (by decide : Even 4)] using hp.2⟩
  obtain ⟨hmean,hv'⟩ := gaussian_moments_of_fourth_bound hclt h4
  have hn (n) : 0 ≤ population n := by unfold population; positivity
  have hmeas := A.measurable_zeroPosterior_index hf hu (A.zeroIndex f δ) (A.measurable_zeroIndex hf δ)
  refine ⟨hmean.congr (fun n => ?_), ?_⟩
  · have hi : Integrable (fun ω => A.zeroPosterior f u n ω (A.zeroIndex f δ n ω))
        (runLaw M.toSamplerData n) :=
      .of_bound (hmeas n).aestronglyMeasurable U
        (ae_of_all _ fun ω => A.abs_zeroPosterior_le h0 bu n ω _)
    simp only [integral_const_mul, integral_sub hi (integrable_const _),
      integral_const, probReal_univ, one_smul]
  · simpa only [variance_const_mul, variance_sub_const (hmeas _).aestronglyMeasurable,
      Real.sq_sqrt (hn _), Real.coe_toNNReal _ hv] using hv'

end ParticleReview.AdaptiveRule
