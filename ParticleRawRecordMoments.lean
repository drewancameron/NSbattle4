module

public import ParticleFloorTransfer
import all ParticleFloorTransfer
public import ParticleAdaptivePathCov
import all ParticleAdaptiveCutMoments
import all ParticleAdaptiveCutScale

/-! # Continuous record paths and original scales for raw survivor tuning

For fixed marks the physical vector and continuous record path have
the same supremum norm. Use the Gaussian law for the actual continuous
path, keeping all evaluations on the same witness. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set NestedSampling
open scoped Topology
namespace ParticleReview
variable {d a : ℕ} {M : Model d} {κ H : ℝ}

theorem rawRecordPathLaw_of_moments (M : Model d) (hκ : 0 < κ) (hH : 0 ≤ H)
    (f : Fin a → Point d → ℝ) (hf : ∀ i, Measurable (f i))
    (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      (∀ (p : ℕ) (t : Fin p → ClockInterval H) (i : Fin p → Fin a),
        (Q.map (pathEvaluation t i)).toMeasure = multivariateGaussian 0
          (fun u v => rawXiCov M κ (t u) (f (i u)) (t v) (f (i v)))) ∧
      ∀ S : AdaptiveRule M, S = rawRule M κ ∨ S = rawOracleRule M κ →
        S.FloorMoments H →
        TendstoInDistribution (fun n ω => ContinuousMap.pi (fun i =>
          S.fixedRecordPath n hH (hf i) (bf i) ω)) atTop id (runLaw M.toSamplerData) Q.toMeasure ∧
        ProjectedPathMoments H (runLaw M.toSamplerData)
          (fun n ω t i => S.centeredRecord n ω t (f i)) Q
          (fun s i t j => rawXiCov M κ s (f i) t (f j)) := by
  obtain ⟨Q,hL,both⟩ := commonRawGaussianRecordPathLaw M hκ hH f hf bf
  obtain ⟨c,C,h⟩ := rawBand_exists M hκ H
  have hl (p : ℕ) (t : Fin p → ClockInterval H) (i : Fin p → Fin a) :
      (Q.map (pathEvaluation t i)).toMeasure =
        multivariateGaussian 0 (oracleXiCovMatrix M c C κ t (f ∘ i)) := by
    rw [hL]
    exact congrArg (multivariateGaussian 0) (funext fun u => funext fun v =>
      (h.oracleXiCov_eq (t u).2 (t v).2 _ _).symm)
  refine ⟨Q,hL,fun S hS hb => ⟨both S hS,?_⟩⟩
  let F : Fin a → PhysicalTest d := fun i => .recordCut ⟨f i,hf i,bf i,false⟩
  let X n (ω : Noise M.toSamplerData n) := ContinuousMap.pi
    (fun i => S.fixedRecordPath n hH (hf i) (bf i) ω)
  have hm n : Measurable (X n) := ContinuousMap.measurable_iff_eval.mpr fun t =>
    Measurable.of_eval fun i => ContinuousMap.measurable_iff_eval.mp
      (S.measurable_fixedRecordPath n hH (hf i) (bf i)) t
  have hr := S.raw_sup_integral hb F
  exact projectedMoments_of_approximation hH _ Q _
    (integral_pathValue_record_eq_zero M κ h.pos h.lt.le hH f hf bf Q hl)
    (fun s t i j => (covEntry_of_record_evaluations M κ h.pos h.lt.le hH f hf bf Q hl s t i j).trans
      (h.oracleXiCov_eq s.2 t.2 _ _))
    (fun n ω t i => S.centeredRecord n ω t (f i))
    (fun n t => ContinuousMap.measurable_iff_eval.mp (hm n) t)
    (fun n ω => ⟨_,forall_mem_range.mpr (X n ω).norm_coe_le_norm⟩)
    (S.measurable_physical_pathSup F hH)
    (fun j => ⟨_,fun n => ((hr j).choose_spec n).1⟩)
    X (both S hS) hm (fun _ _ => 0) (fun _ => measurable_const)
    (fun _ => memLp_const (0:ℝ)) (by simp)
    (fun n ω t => by change ‖X n ω t - X n ω t‖ ≤ 0; simp)

theorem commonRawGaussianRecordPathLaw_of_moments (M : Model d) (hκ : 0 < κ) (hH : 0 ≤ H)
    (hb : (rawRule M κ).FloorMoments H)
    (f : Fin a → Point d → ℝ) (hf : ∀ i, Measurable (f i))
    (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      (∀ (p : ℕ) (t : Fin p → ClockInterval H) (i : Fin p → Fin a),
        (Q.map (pathEvaluation t i)).toMeasure = multivariateGaussian 0
          (fun u v => rawXiCov M κ (t u) (f (i u)) (t v) (f (i v)))) ∧
      ∀ S : AdaptiveRule M, S = rawRule M κ ∨ S = rawOracleRule M κ →
        TendstoInDistribution (fun n ω => ContinuousMap.pi (fun i =>
          S.fixedRecordPath n hH (hf i) (bf i) ω)) atTop id (runLaw M.toSamplerData) Q.toMeasure ∧
        ProjectedPathMoments H (runLaw M.toSamplerData)
          (fun n ω t i => S.centeredRecord n ω t (f i)) Q
          (fun s i t j => rawXiCov M κ s (f i) t (f j)) := by
  obtain ⟨Q,hL,h⟩ := rawRecordPathLaw_of_moments M hκ hH f hf bf
  refine ⟨Q,hL,fun S hS => h S hS ?_⟩
  rcases hS with rfl | rfl
  · exact hb
  · exact rawOracle_floorMoments M hκ hH

namespace AdaptiveRule

theorem rawRecordAt_bias_covariance (S : AdaptiveRule M) (hκ : 0 < κ) (hH : 0 ≤ H)
    (hS : S = rawRule M κ ∨ S = rawOracleRule M κ) (hm : S.FloorMoments H)
    (f : Fin a → Point d → ℝ) (hf : ∀ i, Measurable (f i))
    (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ClockInterval H, ∀ i,
      Real.sqrt (population n) *
        |(∫ ω, S.recordAt n ω t (f i) ∂runLaw M.toSamplerData n) -
          fluidRecordMean M t (f i)| < ε) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s t : ClockInterval H, ∀ i j,
      |population n * covariance (fun ω => S.recordAt n ω s (f i))
        (fun ω => S.recordAt n ω t (f j)) (runLaw M.toSamplerData n) -
        rawXiCov M κ s (f i) t (f j)| < ε) := by
  obtain ⟨_,_,both⟩ := rawRecordPathLaw_of_moments M hκ hH f hf bf
  exact physical_scale_of_moments (M := M) (fun n ω t i => S.recordAt n ω t (f i))
    (fun _ t i => fluidRecordMean M t (f i)) (both S hS hm).2

end AdaptiveRule
end ParticleReview
