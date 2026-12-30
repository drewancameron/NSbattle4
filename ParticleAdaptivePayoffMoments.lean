module

public import ParticleAdaptivePayoffLLN
import all EvidenceReportedMoments
import ParticleFamilyTransfer

/-! # Moments of adaptive signed totals at the first strict payoff hit

On a fixed horizon beyond the crossing, a small gap error localizes the
index. Otherwise the control of the stopping payoff absorbs the entire
root-population error. This works for a different bounded Borel reporting
mark, with all copies retained and no deterministic cap on the hit. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter NestedSampling
open scoped Topology
namespace ParticleReview.PositivePayoff
variable {d : ℕ} {M : Model d} (g : PositivePayoff d) (A : AdaptiveRule M)
    {δ κ C : ℝ} {f : Point d → ℝ}

def adaptiveObserved (hδ : 0 < δ) (f : Point d → ℝ) (n : ℕ)
    (ω : Noise M.toSamplerData n) : ℝ :=
  A.markedTotal n ω (g.adaptiveIndex A hδ n ω) f

def adaptiveScaled (hδ : 0 < δ) (f : Point d → ℝ) (n : ℕ)
    (ω : Noise M.toSamplerData n) : ℝ :=
  Real.sqrt (population n) * (g.adaptiveObserved A hδ f n ω - ∫ x, f x ∂M.prior)

theorem measurable_adaptiveObserved (hδ : 0 < δ) (hf : Measurable f) (n : ℕ) :
    Measurable (g.adaptiveObserved A hδ f n) :=
  (measurable_from_prod_countable_left
    (f := fun p : Noise M.toSamplerData n × ℕ => A.markedTotal n p.1 p.2 f)
    (fun k => A.measurable_markedTotal n k hf)).comp
      (measurable_id.prodMk (g.measurable_adaptiveIndex A hδ n))

theorem measurable_adaptiveScaled (hδ : 0 < δ) (hf : Measurable f) (n : ℕ) :
    Measurable (g.adaptiveScaled A hδ f n) :=
  ((g.measurable_adaptiveObserved A hδ hf n).sub_const _).const_mul _

theorem adaptiveScaled_eq (hδ : 0 < δ) (f : Point d → ℝ) (n : ℕ)
    (ω : Noise M.toSamplerData n) :
    g.adaptiveScaled A hδ f n ω =
      A.markedFluctuation n ω ((g.adaptiveIndex A hδ n ω : ℝ) / population n) f := by
  rw [AdaptiveRule.markedFluctuation,completed_grid]
  rfl

variable {A}

/-- The uncapped error has a uniform bound at every positive integer order. -/
theorem adaptiveScaled_moments (hκ : 0 < κ) (hA : A = rawRule M κ ∨ A = rawOracleRule M κ)
    (hδ : 0 < δ) (hf : Measurable f) (bf : ∀ x, |f x| ≤ C) (p : ℕ) (hp : 0 < p) :
    ∃ K : ℝ, ∀ n, MemLp (g.adaptiveScaled A hδ f n) p (runLaw M.toSamplerData n) ∧
      lpNorm (g.adaptiveScaled A hδ f n) p (runLaw M.toSamplerData n) ≤ K := by
  obtain ⟨t,ht,heq,_⟩ := g.crossing M hδ
  let H := t+1
  have hH : 0 ≤ H := (ht.trans (lt_add_one t)).le
  have hC := (abs_nonneg _).trans (bf 0)
  obtain ⟨η,hη,hlocal⟩ := g.adaptive_localize_control A hδ ht (lt_add_one t) heq zero_lt_one
  obtain ⟨m,hm⟩ := eventually_atTop.1 hlocal
  obtain ⟨D,_,hD⟩ := raw_markedControl_moments M hκ hH hA hf bf p hp
  obtain ⟨K,_,hY⟩ := raw_markedControl_moments M hκ hH hA g.measurable g.bounded p hp
  let Z := A.markedControl f H
  let Y := A.markedControl g.value H
  let B := Real.sqrt (population m)*(C+C)
  have hB : 0 ≤ B := by unfold B; positivity
  let c := (C+C)/η * (1+δ)
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨B+(D+c*K),fun n => ?_⟩
  let W := (fun _ : Noise M.toSamplerData n => B) + (Z n + c • Y n)
  have hdom (ω) : ‖g.adaptiveScaled A hδ f n ω‖ ≤ W ω := by
    have hz : 0 ≤ Z n ω := A.markedControl_nonneg _ _ _ _
    have hy : 0 ≤ Y n ω := A.markedControl_nonneg _ _ _ _
    change |g.adaptiveScaled A hδ f n ω| ≤ B + (Z n ω + c * Y n ω)
    rw [g.adaptiveScaled_eq]
    let u := (g.adaptiveIndex A hδ n ω : ℝ) / population n
    have hs := A.abs_markedFluctuation_le_crude n ω bf u
    by_cases hn : m ≤ n
    · apply le_add_of_nonneg_of_le hB
      by_cases hx : (1+δ) * Y n ω < Real.sqrt (population n)*η
      · apply le_add_of_le_of_nonneg _ (mul_nonneg hc hy)
        exact A.abs_markedFluctuation_le_control n ω bf
          ⟨by unfold population; positivity, (hm n hn ω hx).1⟩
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
  refine ⟨hW.mono' (g.measurable_adaptiveScaled A hδ hf n).aestronglyMeasurable (ae_of_all _ hdom),
    (lpNorm_mono_real hW hdom).trans ?_⟩
  have hp' : (1:ENNReal) ≤ p := by exact_mod_cast hp
  apply (lpNorm_add_le (memLp_const B) hp').trans
  apply add_le_add (by simp [hp.ne',Real.norm_of_nonneg hB])
  apply (lpNorm_add_le (hD n).1 hp').trans
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hc]
  exact add_le_add (hD n).2 (mul_le_mul_of_nonneg_left (hY n).2 hc)

/-- A centered scalar Gaussian limit, possibly degenerate, determines both
the scaled bias and the actual scaled variance of the uncapped observation. -/
theorem adaptive_bias_variance (hκ : 0 < κ) (hA : A = rawRule M κ ∨ A = rawOracleRule M κ)
    (hδ : 0 < δ) (hf : Measurable f) (bf : ∀ x, |f x| ≤ C) {v : ℝ} (hv : 0 ≤ v)
    (hclt : TendstoInDistribution (g.adaptiveScaled A hδ f) atTop id (runLaw M.toSamplerData)
      (gaussianReal 0 v.toNNReal)) :
    Tendsto (fun n => Real.sqrt (population n) *
      ((∫ ω, g.adaptiveObserved A hδ f n ω ∂runLaw M.toSamplerData n) - ∫ x, f x ∂M.prior))
      atTop (𝓝 0) ∧
    Tendsto (fun n => population n * variance (g.adaptiveObserved A hδ f n)
      (runLaw M.toSamplerData n)) atTop (𝓝 v) := by
  obtain ⟨K,hK⟩ := g.adaptiveScaled_moments hκ hA hδ hf bf 4 (by decide)
  norm_num only [Nat.cast_ofNat] at hK
  have h4 (n) : MemLp (g.adaptiveScaled A hδ f n) 4 (runLaw M.toSamplerData n) ∧
      (∫ ω, g.adaptiveScaled A hδ f n ω ^ 4 ∂runLaw M.toSamplerData n) ≤ K^4 := by
    obtain ⟨hX,hn⟩ := hK n
    have hp := integral_nonneg_pow_bound (p := 4) (by decide)
      (fun ω => norm_nonneg (g.adaptiveScaled A hδ f n ω)) hX.norm
      ((lpNorm_norm hX.aestronglyMeasurable _).le.trans hn)
    exact ⟨hX,by simpa only [Real.norm_eq_abs,Even.pow_abs (by decide : Even 4)] using hp.2⟩
  obtain ⟨hm,hv'⟩ := gaussian_moments_of_fourth_bound hclt h4
  have hn (n) : 0 ≤ population n := by unfold population; positivity
  refine ⟨hm.congr (fun n => ?_), ?_⟩
  · have hi : Integrable (g.adaptiveObserved A hδ f n) (runLaw M.toSamplerData n) :=
      .of_bound (g.measurable_adaptiveObserved A hδ hf n).aestronglyMeasurable C
        (ae_of_all _ fun ω => A.abs_markedTotal_le n ω _ bf)
    simp only [adaptiveScaled, integral_const_mul, integral_sub hi (integrable_const _),
      integral_const, probReal_univ, one_smul]
  · unfold adaptiveScaled at hv'
    simpa only [variance_const_mul,
      variance_sub_const (g.measurable_adaptiveObserved A hδ hf _).aestronglyMeasurable,
      Real.sq_sqrt (hn _), Real.coe_toNNReal _ hv] using hv'

end ParticleReview.PositivePayoff
