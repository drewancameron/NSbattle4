module

public import ParticleE2Variance
public import ParticleE2Bounds
public import ParticleE2Population
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # E2. Exact rare-threshold coefficient for the original Gaussian proposal

The row limit is taken separately at each fixed b. Only then does b tend
to infinity. The proposal covariance and number of attempts belong to M
and remain fixed. The initial cloud contributes the entire first summand. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter NestedSampling
open scoped Topology
namespace ParticleReview
variable {d : ℕ} (M : Model d) {x : Point d}

theorem rareCoefficient_integrable (x : Point d) :
    IntegrableOn (fun s => r s * rareDecay M x s) (Ioi 0) := by
  have hm : Measurable (fun v => rareHolding M v x) := (measurable_rareHolding M).of_uncurry_right
  have hg : Measurable (fun q : ℝ × ℝ =>
      (Ioi q.1).indicator (fun v => 1 - rareHolding M v x) q.2) := by
    simp only [indicator,mem_Ioi]
    exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      (measurable_const.sub (hm.comp measurable_snd)) measurable_const
  have hi : Measurable (fun s => ∫ v in Ioi s, 1 - rareHolding M v x) := by
    simp_rw [← integral_indicator measurableSet_Ioi]
    exact hg.stronglyMeasurable.integral_prod_right'.measurable
  have hd : Measurable (rareDecay M x) := Real.measurable_exp.comp (measurable_const.mul hi)
  exact Integrable.mono' (integrableOn_exp_neg_Ioi 0)
    ((Real.measurable_exp.comp measurable_id.neg).mul hd).aestronglyMeasurable
    (ae_of_all _ fun s => by
      rw [r,Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
        (rareDecay_mem_Ioc M x s).1.le)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (rareDecay_mem_Ioc M x s).2)

theorem rareBirth_limit (hx : M.V x = 0) :
    Tendsto (fun b => r b * ∫ s in Ioo 0 b, rareVariance M s b) atTop
      (𝓝 (∫ s in Ioi (0:ℝ), r s * rareDecay M x s)) := by
  let F (b : ℝ) := (Ioo 0 b).indicator (fun s => r b * rareVariance M s b)
  have he (b : ℝ) : r b * (∫ s in Ioo 0 b, rareVariance M s b) =
      ∫ s in Ioi (0:ℝ), F b s := by
    unfold F
    rw [← integral_const_mul,setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr Ioo_subset_Ioi_self]
  simp_rw [he]
  apply tendsto_integral_filter_of_dominated_convergence r
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with b hb
    have hi : Integrable (F b) volume :=
      (integrable_indicator_iff measurableSet_Ioo).mpr ((rareVariance_integrableOn M hb).const_mul (r b))
    exact hi.aestronglyMeasurable.restrict
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with b hb
    refine ae_of_all _ fun s => ?_
    by_cases hv : s ∈ Ioo 0 b
    · have h := rareVariance_bound M hb hv.1.le hv.2.le
      rw [show F b s = _ from indicator_of_mem hv _,Real.norm_eq_abs,abs_of_nonneg h.1]
      exact h.2
    · rw [show F b s = 0 from indicator_of_notMem hv _,norm_zero]
      exact (Real.exp_pos _).le
  · exact integrableOn_exp_neg_Ioi 0
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    apply (rareVariance_limit M hx (le_of_lt hs)).congr'
    filter_upwards [eventually_gt_atTop s] with b hb
    exact (indicator_of_mem (show s ∈ Ioo 0 b from ⟨hs,hb⟩)
      (fun v => r b * rareVariance M v b)).symm

/-- The diagonal of G2T.40 at the strict terminal cut of one. -/
theorem rareThreshold_limit (hx : M.V x = 0) :
    Tendsto (fun b => r b * xiCov M b (cutTest M (r b) (fun _ => 1))
      b (cutTest M (r b) (fun _ => 1))) atTop (𝓝 (rareCoefficient M x)) := by
  have h0 := rareVariance_limit M hx (le_refl 0)
  rw [show r 0 = 1 by simp [r],one_mul] at h0
  have he : fluidLiveMean M 0 = fun h => ∫ y, h y ∂M.prior := by
    funext h
    simp [fluidLiveMean,r,cutTest,M.mass_lt_one]
  apply (h0.add (rareBirth_limit M hx)).congr'
  exact Eventually.of_forall fun b => by
    simp only [xiCov,min_self,mul_add,rareVariance,he,rareClock]

/-- The actual current log clock after ⌊Nb⌋ events, with N → ∞ first. -/
theorem rareClock_iterated (hx : M.V x = 0) :
    Tendsto (fun b => r b * limUnder atTop (fun n => population n * covariance
      (fun ω => -Real.log (currentMass M n ω (completed n b)))
      (fun ω => -Real.log (currentMass M n ω (completed n b)))
      (runLaw M.toSamplerData n))) atTop (𝓝 (rareCoefficient M x)) := by
  apply (rareThreshold_limit M hx).congr'
  filter_upwards [eventually_ge_atTop 0] with b hb
  rw [(rareClock_population M hb).limUnder_eq]

/-- Capped strict clearance. The cap can depend on the fixed level b. -/
theorem rareHit_iterated (hx : M.V x = 0) (H : ℝ → ℝ) (hH : ∀ b, 0 ≤ b → b < H b) :
    Tendsto (fun b => r b * limUnder atTop (fun n => population n *
      covariance (hitTime (.gaussian M) (H b) b n) (hitTime (.gaussian M) (H b) b n)
        (runLaw M.toSamplerData n))) atTop (𝓝 (rareCoefficient M x)) := by
  apply (rareThreshold_limit M hx).congr'
  filter_upwards [eventually_ge_atTop 0] with b hb
  rw [(rareHit_population M (b := b) (H := H b) ⟨hb,hH b hb⟩).limUnder_eq]

/-- Relative variance of the capped product estimate, with the true mass
squared in the denominator of the inner limit. -/
theorem rareSurvival_iterated (hx : M.V x = 0) (H : ℝ → ℝ) (hH : ∀ b, 0 ≤ b → b < H b) :
    Tendsto (fun b => r b * limUnder atTop (fun n => population n *
      covariance (survival (.gaussian M) (H b) b n) (survival (.gaussian M) (H b) b n)
        (runLaw M.toSamplerData n) / (r b)^2)) atTop (𝓝 (rareCoefficient M x)) := by
  apply (rareThreshold_limit M hx).congr'
  filter_upwards [eventually_ge_atTop 0] with b hb
  rw [(rareSurvival_population M (b := b) (H := H b) ⟨hb,hH b hb⟩).limUnder_eq]

end ParticleReview
