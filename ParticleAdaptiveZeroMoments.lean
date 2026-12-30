module

public import ParticleAdaptiveZeroLLN
import all EvidenceReportedMoments
import ParticleFamilyTransfer

/-! # Actual moments with a nonnegative adaptive stopping payoff

The report uses a bounded signed mark at the first strict hit. On a miss
it uses the initial live mean. The localization estimate absorbs every
exceptional stream, including misses, into the finite-horizon control of
the stopping payoff. No conditioning on success is needed. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter NestedSampling
open scoped Topology
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (A : AdaptiveRule M)
    {δ κ t U C : ℝ} {f g : Point d → ℝ}

def zeroObserved (f : Point d → ℝ) (δ : ℝ) (g : Point d → ℝ) (n : ℕ)
    (ω : Noise M.toSamplerData n) : ℝ :=
  A.markedTotal n ω (A.zeroIndex f δ n ω) g

def zeroScaled (f : Point d → ℝ) (δ : ℝ) (g : Point d → ℝ) (n : ℕ)
    (ω : Noise M.toSamplerData n) : ℝ :=
  Real.sqrt (population n) * (A.zeroObserved f δ g n ω - ∫ x, g x ∂M.prior)

theorem zeroObserved_of_miss {n : ℕ} {ω : Noise M.toSamplerData n}
    (h : ¬ A.zeroHit f δ n ω) (g : Point d → ℝ) :
    A.zeroObserved f δ g n ω = A.liveMean n ω 0 g := by
  rw [zeroObserved, A.zeroIndex_of_not_hit h, markedTotal_zero]

theorem measurable_zeroObserved (hf : Measurable f) (δ : ℝ) (hg : Measurable g) (n : ℕ) :
    Measurable (A.zeroObserved f δ g n) :=
  (measurable_from_prod_countable_left
    (f := fun p : Noise M.toSamplerData n × ℕ => A.markedTotal n p.1 p.2 g)
    (fun k => A.measurable_markedTotal n k hg)).comp
      (measurable_id.prodMk (A.measurable_zeroIndex hf δ n))

theorem measurable_zeroScaled (hf : Measurable f) (δ : ℝ) (hg : Measurable g) (n : ℕ) :
    Measurable (A.zeroScaled f δ g n) :=
  ((A.measurable_zeroObserved hf δ hg n).sub_const _).const_mul _

theorem zeroScaled_eq (f : Point d → ℝ) (δ : ℝ) (g : Point d → ℝ) (n : ℕ)
    (ω : Noise M.toSamplerData n) :
    A.zeroScaled f δ g n ω =
      A.markedFluctuation n ω ((A.zeroIndex f δ n ω : ℝ) / population n) g := by
  rw [markedFluctuation,completed_grid]
  rfl

/-- The uncapped error has a uniform bound at every positive integer order. -/
theorem zeroScaled_moments (hκ : 0 < κ) (hA : A = rawRule M κ ∨ A = rawOracleRule M κ)
    (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) (hb : ∀ x, |f x| ≤ U)
    (hδ : 0 < δ) (ht : 0 < t) (_heq : zeroGapCentre M f δ t = 0)
    (hl : ∀ s, 0 ≤ s → s < t → 0 < zeroGapCentre M f δ s)
    (hr : ∀ s, t < s → zeroGapCentre M f δ s < 0)
    (hg : Measurable g) (bg : ∀ x, |g x| ≤ C) (p : ℕ) (hp : 0 < p) :
    ∃ K : ℝ, ∀ n, MemLp (A.zeroScaled f δ g n) p (runLaw M.toSamplerData n) ∧
      lpNorm (A.zeroScaled f δ g n) p (runLaw M.toSamplerData n) ≤ K := by
  let H := t+1
  have hH : 0 ≤ H := (ht.trans (lt_add_one t)).le
  have hC := (abs_nonneg _).trans (bg 0)
  obtain ⟨η,hη,hlocal⟩ := A.zero_localize_control hf h0 hb hδ ht (lt_add_one t) hl hr zero_lt_one
  obtain ⟨m,hm⟩ := eventually_atTop.1 hlocal
  obtain ⟨D,_,hD⟩ := raw_markedControl_moments M hκ hH hA hg bg p hp
  obtain ⟨K,_,hY⟩ := raw_markedControl_moments M hκ hH hA hf hb p hp
  let Z := A.markedControl g H
  let Y := A.markedControl f H
  let B := Real.sqrt (population m)*(C+C)
  have hB : 0 ≤ B := by unfold B; positivity
  let c := (C+C)/η * (1+δ)
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨B+(D+c*K),fun n => ?_⟩
  let W := (fun _ : Noise M.toSamplerData n => B) + (Z n + c • Y n)
  have hdom (ω) : ‖A.zeroScaled f δ g n ω‖ ≤ W ω := by
    have hz : 0 ≤ Z n ω := A.markedControl_nonneg _ _ _ _
    have hy : 0 ≤ Y n ω := A.markedControl_nonneg _ _ _ _
    change |A.zeroScaled f δ g n ω| ≤ B + (Z n ω + c * Y n ω)
    rw [A.zeroScaled_eq]
    let u := (A.zeroIndex f δ n ω : ℝ) / population n
    have hs := A.abs_markedFluctuation_le_crude n ω bg u
    by_cases hn : m ≤ n
    · apply le_add_of_nonneg_of_le hB
      by_cases hx : (1+δ) * Y n ω < Real.sqrt (population n)*η
      · apply le_add_of_le_of_nonneg _ (mul_nonneg hc hy)
        exact A.abs_markedFluctuation_le_control n ω bg
          ⟨by unfold population; positivity, (hm n hn ω hx).2.1⟩
      · apply le_add_of_nonneg_of_le hz
        apply hs.trans
        rw [show c * Y n ω = (C+C)/η * ((1+δ) * Y n ω) by unfold c; ring]
        apply le_trans _ (mul_le_mul_of_nonneg_left (le_of_not_gt hx) (by positivity))
        exact le_of_eq (by field_simp)
    · refine le_add_of_le_of_nonneg (hs.trans ?_) (add_nonneg hz (mul_nonneg hc hy))
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by
        unfold population
        exact add_le_add (Nat.cast_le.mpr (Nat.le_of_not_ge hn)) le_rfl)) (by positivity)
  have hW : MemLp W p (runLaw M.toSamplerData n) :=
    (memLp_const B).add ((hD n).1.add ((hY n).1.const_smul c))
  refine ⟨hW.mono' (A.measurable_zeroScaled hf δ hg n).aestronglyMeasurable (ae_of_all _ hdom),
    (lpNorm_mono_real hW hdom).trans ?_⟩
  have hp' : (1:ENNReal) ≤ p := by exact_mod_cast hp
  apply (lpNorm_add_le (memLp_const B) hp').trans
  apply add_le_add (by simp [hp.ne',Real.norm_of_nonneg hB])
  apply (lpNorm_add_le (hD n).1 hp').trans
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hc]
  exact add_le_add (hD n).2 (mul_le_mul_of_nonneg_left (hY n).2 hc)

/-- Uniform absolute moment bounds in integral form, including the fallback. -/
theorem zeroScaled_abs_moments (hκ : 0 < κ) (hA : A = rawRule M κ ∨ A = rawOracleRule M κ)
    (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) (hb : ∀ x, |f x| ≤ U)
    (hδ : 0 < δ) (ht : 0 < t) (heq : zeroGapCentre M f δ t = 0)
    (hl : ∀ s, 0 ≤ s → s < t → 0 < zeroGapCentre M f δ s)
    (hr : ∀ s, t < s → zeroGapCentre M f δ s < 0)
    (hg : Measurable g) (bg : ∀ x, |g x| ≤ C) (p : ℕ) (hp : 0 < p) :
    ∃ K : ℝ, ∀ n,
      Integrable (fun ω => |A.zeroScaled f δ g n ω| ^ p) (runLaw M.toSamplerData n) ∧
      (∫ ω, |A.zeroScaled f δ g n ω| ^ p ∂runLaw M.toSamplerData n) ≤ K := by
  obtain ⟨K,hK⟩ := A.zeroScaled_moments hκ hA hf h0 hb hδ ht heq hl hr hg bg p hp
  refine ⟨K^p,fun n => ?_⟩
  obtain ⟨hX,hn⟩ := hK n
  exact integral_nonneg_pow_bound hp (fun ω => norm_nonneg (A.zeroScaled f δ g n ω)) hX.norm
    ((lpNorm_norm hX.aestronglyMeasurable _).le.trans hn)

/-- A centered scalar Gaussian limit, possibly degenerate, determines both
the scaled bias and the actual scaled variance of the uncapped observation. -/
theorem zero_bias_variance (hκ : 0 < κ) (hA : A = rawRule M κ ∨ A = rawOracleRule M κ)
    (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) (hb : ∀ x, |f x| ≤ U)
    (hδ : 0 < δ) (ht : 0 < t) (heq : zeroGapCentre M f δ t = 0)
    (hl : ∀ s, 0 ≤ s → s < t → 0 < zeroGapCentre M f δ s)
    (hr : ∀ s, t < s → zeroGapCentre M f δ s < 0)
    (hg : Measurable g) (bg : ∀ x, |g x| ≤ C) {v : ℝ} (hv : 0 ≤ v)
    (hclt : TendstoInDistribution (A.zeroScaled f δ g) atTop id (runLaw M.toSamplerData)
      (gaussianReal 0 v.toNNReal)) :
    Tendsto (fun n => Real.sqrt (population n) *
      ((∫ ω, A.zeroObserved f δ g n ω ∂runLaw M.toSamplerData n) - ∫ x, g x ∂M.prior))
      atTop (𝓝 0) ∧
    Tendsto (fun n => population n * variance (A.zeroObserved f δ g n)
      (runLaw M.toSamplerData n)) atTop (𝓝 v) := by
  obtain ⟨K,hK⟩ := A.zeroScaled_moments hκ hA hf h0 hb hδ ht heq hl hr hg bg 4 (by decide)
  norm_num only [Nat.cast_ofNat] at hK
  have h4 (n) : MemLp (A.zeroScaled f δ g n) 4 (runLaw M.toSamplerData n) ∧
      (∫ ω, A.zeroScaled f δ g n ω ^ 4 ∂runLaw M.toSamplerData n) ≤ K^4 := by
    obtain ⟨hX,hn⟩ := hK n
    have hp := integral_nonneg_pow_bound (p := 4) (by decide)
      (fun ω => norm_nonneg (A.zeroScaled f δ g n ω)) hX.norm
      ((lpNorm_norm hX.aestronglyMeasurable _).le.trans hn)
    exact ⟨hX,by simpa only [Real.norm_eq_abs,Even.pow_abs (by decide : Even 4)] using hp.2⟩
  obtain ⟨hm,hv'⟩ := gaussian_moments_of_fourth_bound hclt h4
  have hn (n) : 0 ≤ population n := by unfold population; positivity
  refine ⟨hm.congr (fun n => ?_), ?_⟩
  · have hi : Integrable (A.zeroObserved f δ g n) (runLaw M.toSamplerData n) :=
      .of_bound (A.measurable_zeroObserved hf δ hg n).aestronglyMeasurable C
        (ae_of_all _ fun ω => A.abs_markedTotal_le n ω _ bg)
    simp only [zeroScaled, integral_const_mul, integral_sub hi (integrable_const _),
      integral_const, probReal_univ, one_smul]
  · unfold zeroScaled at hv'
    simpa only [variance_const_mul,
      variance_sub_const (A.measurable_zeroObserved hf δ hg _).aestronglyMeasurable,
      Real.sq_sqrt (hn _), Real.coe_toNNReal _ hv] using hv'

end ParticleReview.AdaptiveRule
