module

public import ParticleAdaptivePathCov
public import ParticleAdaptivePathSup
public import RecordCutPathMoments
import all FullObservationMoments

/-! # Moments of the common Gaussian record path law

G5.65–68 for the fixed-record coordinates. The actual paths are continuous.
Along any subsequence evaluate at convergent deterministic time tuples,
then use the higher supremum moments to pass to expectations. This gives
uniform mean and covariance limits without coupling the two algorithms. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set NestedSampling
open scoped Topology
namespace ParticleReview
variable {d a : ℕ} {M : Model d} {c C H : ℝ}

namespace AdaptiveRule
variable (S : AdaptiveRule M) (κ : ℝ) (hc : 0 < c) (hcC : c ≤ C)
    (hS : S = clippedRule M c C κ ∨ S = oracleRule M c C κ)
include hS hc hcC

/-- All seven path moment clauses on the same witness as the uniform CLT. -/
theorem recordPathMoments (hH : 0 ≤ H) (f : Fin a → Point d → ℝ)
    (hf : ∀ i, Measurable (f i)) (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B)
    (Q : ProbabilityMeasure (LimitPaths H (Fin a)))
    (hQ : TendstoInDistribution (fun n ω => ContinuousMap.pi (fun i =>
      S.fixedRecordPath n hH (hf i) (bf i) ω)) atTop id (runLaw M.toSamplerData) Q.toMeasure)
    (hL : ∀ (p : ℕ) (t : Fin p → ClockInterval H) (i : Fin p → Fin a),
      (Q.map (pathEvaluation t i)).toMeasure =
        multivariateGaussian 0 (oracleXiCovMatrix M c C κ t (f ∘ i))) :
    ProjectedPathMoments H (runLaw M.toSamplerData)
      (fun n ω t i => S.centeredRecord n ω t (f i)) Q
      (fun s i t j => oracleXiCov M c C κ s (f i) t (f j)) := by
  let W (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) i := S.centeredRecord n ω t (f i)
  let X n (ω : Noise M.toSamplerData n) := ContinuousMap.pi
    (fun i => S.fixedRecordPath n hH (hf i) (bf i) ω)
  have hm n : Measurable (X n) := ContinuousMap.measurable_iff_eval.mpr fun t =>
    Measurable.of_eval fun i => ContinuousMap.measurable_iff_eval.mp
      (S.measurable_fixedRecordPath n hH (hf i) (bf i)) t
  have hb n ω : BddAbove (range fun t : ClockInterval H => ‖W n ω t‖) :=
    ⟨‖X n ω‖,forall_mem_range.mpr fun t => (X n ω).norm_coe_le_norm t⟩
  have hr := S.recordPathSup_integral_pow κ hc hcC hS hH f hf bf
  have hlim := S.recordPathSup_moments κ hc hcC hS hH f hf bf Q hQ
  have hev := evaluationMoments_of_moving_product_clt (W := W) (P := runLaw M.toSamplerData)
    (K := fun s i t j => oracleXiCov M c C κ s (f i) t (f j)) (Q := Q)
    hb hr (fun j => (hlim j).1)
    (fun _ => moving_product_of_uniform_approximation hH _ Q W X
      (fun n t => ContinuousMap.measurable_iff_eval.mp (hm n) t) hQ hm
      (fun _ _ => 0) (fun _ => measurable_const) (fun _ => memLp_const (0:ℝ))
      (by simp) (fun n ω t => by change ‖X n ω t - X n ω t‖ ≤ 0; simp))
    (integral_pathValue_record_eq_zero M κ hc hcC hH f hf bf Q hL)
    (covEntry_of_record_evaluations M κ hc hcC hH f hf bf Q hL)
  exact ⟨hev, fun n j => ((hr j).choose_spec n).1, fun j => (hlim j).1,
    fun k _ => ⟨_,fun n => ((hr (2*k)).choose_spec n).2⟩, fun j _ => (hlim j).2⟩

end AdaptiveRule

/-- The two row laws have the same Gaussian limit and the same limits for
every mixed evaluation moment and every integer moment of the path supremum. -/
theorem commonGaussianRecordPathLaw_with_moments (M : Model d) (hc : 0 < c)
    (hcC : c ≤ C) (κ : ℝ) (hH : 0 ≤ H) (f : Fin a → Point d → ℝ)
    (hf : ∀ i, Measurable (f i)) (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      (∀ (p : ℕ) (t : Fin p → ClockInterval H) (i : Fin p → Fin a),
        (Q.map (pathEvaluation t i)).toMeasure =
          multivariateGaussian 0 (oracleXiCovMatrix M c C κ t (f ∘ i))) ∧
      ∀ S : AdaptiveRule M, S = clippedRule M c C κ ∨ S = oracleRule M c C κ →
        TendstoInDistribution (fun n ω => ContinuousMap.pi (fun i =>
          S.fixedRecordPath n hH (hf i) (bf i) ω)) atTop id (runLaw M.toSamplerData) Q.toMeasure ∧
        ProjectedPathMoments H (runLaw M.toSamplerData)
          (fun n ω t i => S.centeredRecord n ω t (f i)) Q
          (fun s i t j => oracleXiCov M c C κ s (f i) t (f j)) := by
  obtain ⟨Q,h₁,h₂,hL⟩ := commonGaussianRecordPathLaw M hc hcC κ hH f hf bf
  refine ⟨Q,hL,fun S hS => ?_⟩
  have hQ : TendstoInDistribution (fun n ω => ContinuousMap.pi (fun i =>
      S.fixedRecordPath n hH (hf i) (bf i) ω)) atTop id (runLaw M.toSamplerData) Q.toMeasure := by
    rcases hS with rfl | rfl
    · exact h₁
    · exact h₂
  exact ⟨hQ,S.recordPathMoments κ hc hcC hS hH f hf bf Q hQ hL⟩

end ParticleReview
