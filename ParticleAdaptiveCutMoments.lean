module

public import ParticleAdaptiveCutSup
public import ParticleAdaptiveCutScale
import all FullObservationMoments

/-! # G5.65–69 for the common record and moving-cut law

The raw vector is compared with its own polygon in row L². We pass to
moments using the bounds at twice the desired order. Allowing convergent
tuples of deterministic times along subsequences gives the uniform limits
for means and two-time covariances on the entire closed interval. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set NestedSampling
open scoped Topology
namespace ParticleReview
variable {d a : ℕ} {M : Model d} {H c C : ℝ}

/-- Moment transfer to a finite vector approximated on its own row. -/
private theorem projectedMoments_of_approximation
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (hH : 0 ≤ H)
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (Q : ProbabilityMeasure (LimitPaths H (Fin a)))
    (K : ℝ → Fin a → ℝ → Fin a → ℝ)
    (hz : ∀ (t : ClockInterval H) j, (∫ w, pathValue w t j ∂Q.toMeasure) = 0)
    (hc : ∀ (s t : ClockInterval H) i j, covEntry Q.toMeasure pathValue s i t j = K s i t j)
    (W : (n : ℕ) → Ω n → ℝ → Fin a → ℝ)
    (hW : ∀ n (t : ClockInterval H), Measurable (fun ω => W n ω t))
    (hb : ∀ n ω, BddAbove (range fun t : ClockInterval H => ‖W n ω t‖))
    (hm : ∀ n, Measurable (fun ω => pathSup H (W n ω)))
    (hr : ∀ j : ℕ, ∃ B : ℝ, ∀ n,
      Integrable (fun ω => pathSup H (W n ω) ^ j) (P n) ∧
      (∫ ω, pathSup H (W n ω) ^ j ∂P n) ≤ B)
    (X : (n : ℕ) → Ω n → LimitPaths H (Fin a))
    (hX : TendstoInDistribution X atTop id P Q.toMeasure)
    (hmX : ∀ n, Measurable (X n)) (E : (n : ℕ) → Ω n → ℝ)
    (hmE : ∀ n, Measurable (E n)) (hiE : ∀ n, MemLp (E n) 2 (P n))
    (htE : Tendsto (fun n => lpNorm (E n) 2 (P n)) atTop (𝓝 0))
    (hclose : ∀ n ω (t : ClockInterval H), ‖W n ω t - X n ω t‖ ≤ E n ω) :
    ProjectedPathMoments H P W Q K := by
  have hs : TendstoInDistribution (fun n ω => pathSup H (W n ω)) atTop
      (fun w => pathSup H (pathValue w)) P Q.toMeasure := by
    have hn := hX.continuous_comp (g := fun x => ‖x‖) continuous_norm
    have h := perturbation_of_row_L2 hn hm (fun n => (hmX n).norm) hmE hiE htE
      (fun n ω => sup_difference_le hH (W n ω) (X n ω) (hb n ω) (hclose n ω))
    exact h.congr (fun _ => ae_of_all _ fun _ => rfl) (ae_of_all _ fun w => (pathValue_sup_eq_norm w).symm)
  have hpow (p : ℕ) :
      Integrable (fun w => pathSup H (pathValue w) ^ p) Q.toMeasure ∧
      Tendsto (fun n => ∫ ω, pathSup H (W n ω) ^ p ∂P n) atTop
        (𝓝 (∫ w, pathSup H (pathValue w) ^ p ∂Q.toMeasure)) := by
    obtain ⟨B,hB⟩ := hr (p*2)
    exact integral_tendsto_of_dist_and_row_sq_bound (hs.continuous_comp (continuous_id.pow p))
      (B := B) (fun n => by simpa only [Function.comp_apply, ← pow_mul] using hB n)
  have he := evaluationMoments_of_moving_product_clt (W := W) (P := P) (Q := Q) (K := K)
    hb hr (fun p => (hpow p).1)
    (fun _ => moving_product_of_uniform_approximation hH P Q W X hW hX hmX E hmE hiE htE hclose)
    hz hc
  exact ⟨he, fun n j => ((hr j).choose_spec n).1, fun j => (hpow j).1,
    fun k _ => ⟨_,fun n => ((hr (2*k)).choose_spec n).2⟩, fun j _ => (hpow j).2⟩

namespace AdaptiveRule

/-- All four conclusions concern exactly the same path law Q. -/
structure RecordCutPathCLT (S : AdaptiveRule M) (c C κ : ℝ)
    (F : Fin a → RecordCutTest d) (Q : ProbabilityMeasure (LimitPaths H (Fin a))) : Prop where
  raw : J1Weak H (runLaw M.toSamplerData) Q.toMeasure (S.recordCutValue F) pathValue
  uniform : UniformWeak H (runLaw M.toSamplerData) Q.toMeasure (S.recordCutPolygon F H) pathValue
  rawMoments : ProjectedPathMoments H (runLaw M.toSamplerData) (S.recordCutValue F) Q
    (fun s i t j => oracleXiCov M c C κ s ((F i).test M s) t ((F j).test M t))
  polygonMoments : ProjectedPathMoments H (runLaw M.toSamplerData) (S.recordCutPolygon F H) Q
    (fun s i t j => oracleXiCov M c C κ s ((F i).test M s) t ((F j).test M t))

theorem recordCutPathCLT_of_convergence (S : AdaptiveRule M) (κ : ℝ) (hc : 0 < c)
    (hcC : c ≤ C) (hS : S = clippedRule M c C κ ∨ S = oracleRule M c C κ)
    (F : Fin a → RecordCutTest d) (hH : 0 ≤ H) (Q : ProbabilityMeasure (LimitPaths H (Fin a)))
    (hL : RecordCutEvaluations M c C κ F Q) (hQ : S.RecordCutConvergence F Q) :
    S.RecordCutPathCLT c C κ F Q := by
  let K := fun s i t j => oracleXiCov M c C κ s ((F i).test M s) t ((F j).test M t)
  have hz := integral_pathValue_recordCut_eq_zero M κ hc hcC F hH Q hL
  have hk := covEntry_of_recordCut_evaluations M κ hc hcC F hH Q hL
  have hr := S.recordCut_pathSup_integral_pow κ hc hcC hS F hH
  have hm := S.measurable_recordCutPolygonPath F H
  obtain ⟨hmE,hiE,htE⟩ := S.recordCut_polygon_pathSup_error κ hc hcC hS F hH
  refine ⟨hQ.raw,hQ.uniform,?_,?_⟩
  · exact projectedMoments_of_approximation hH _ Q K hz hk (S.recordCutValue F)
      (fun n => (S.finiteJumpExpansion_recordCut F hH n).measurable_value)
      (fun n => (S.finiteJumpExpansion_recordCut F hH n).bounded)
      (S.measurable_recordCut_raw_pathSup F hH)
      (fun j => ⟨_,fun n => ((hr j).choose_spec n).1⟩)
      _ hQ.polygon hm _ hmE hiE htE (S.recordCut_error_le F hH)
  · exact projectedMoments_of_approximation hH _ Q K hz hk (S.recordCutPolygon F H)
      (fun n t => ContinuousMap.measurable_iff_eval.mp (hm n) t)
      (fun n ω => ⟨_,forall_mem_range.mpr (S.recordCutPolygonPath F H n ω).norm_coe_le_norm⟩)
      (S.measurable_recordCut_polygon_pathSup F H)
      (fun j => ⟨_,fun n => ((hr j).choose_spec n).2⟩)
      _ hQ.polygon hm (fun _ _ => 0) (fun _ => measurable_const) (fun _ => memLp_const (0:ℝ))
      (by simp) (fun n ω t => by
        change ‖S.recordCutPolygonPath F H n ω t - S.recordCutPolygonPath F H n ω t‖ ≤ 0
        simp)

end AdaptiveRule

/-- G5.32 and G5.65–68. One centred Gaussian law gives both path limits and
both moment packages for each rule on its own run. Each entry of the list
can independently request a whole record or its moving strict cut. -/
theorem commonGaussianRecordCutPathLaw_with_moments (M : Model d) (hc : 0 < c)
    (hcC : c ≤ C) (κ : ℝ) (hH : 0 ≤ H) (F : Fin a → RecordCutTest d) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      RecordCutEvaluations M c C κ F Q ∧
      ∀ S : AdaptiveRule M, S = clippedRule M c C κ ∨ S = oracleRule M c C κ →
        S.RecordCutPathCLT c C κ F Q := by
  obtain ⟨Q,hL,both⟩ := commonGaussianRecordCutPathLaw M hc hcC κ hH F
  exact ⟨Q,hL,fun S hS => S.recordCutPathCLT_of_convergence κ hc hcC hS F hH Q hL (both S hS)⟩

/-- G5.69 on the original observation scale, uniformly over the time square.
A moving entry uses the trimmed fluid mean by RecordCutTest.fluidMean. -/
theorem AdaptiveRule.recordCut_bias_covariance (S : AdaptiveRule M) (κ : ℝ)
    (hc : 0 < c) (hcC : c ≤ C) (hS : S = clippedRule M c C κ ∨ S = oracleRule M c C κ)
    (hH : 0 ≤ H) (F : Fin a → RecordCutTest d) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ClockInterval H, ∀ i,
      Real.sqrt (population n) *
        |(∫ ω, S.recordAt n ω t ((F i).test M t) ∂runLaw M.toSamplerData n) -
          fluidRecordMean M t ((F i).test M t)| < ε) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s t : ClockInterval H, ∀ i j,
      |population n * covariance (fun ω => S.recordAt n ω s ((F i).test M s))
        (fun ω => S.recordAt n ω t ((F j).test M t)) (runLaw M.toSamplerData n) -
        oracleXiCov M c C κ s ((F i).test M s) t ((F j).test M t)| < ε) := by
  obtain ⟨Q,_,both⟩ := commonGaussianRecordCutPathLaw_with_moments M hc hcC κ hH F
  exact S.recordCut_bias_covariance_of_moments F Q (both S hS).rawMoments

/-- The same uniform limits hold after interpolating the unscaled
observations, with the original fluid centre at the evaluation time. -/
theorem AdaptiveRule.recordCutPolygon_bias_covariance (S : AdaptiveRule M) (κ : ℝ)
    (hc : 0 < c) (hcC : c ≤ C) (hS : S = clippedRule M c C κ ∨ S = oracleRule M c C κ)
    (hH : 0 ≤ H) (F : Fin a → RecordCutTest d) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ClockInterval H, ∀ i,
      Real.sqrt (population n) *
        |(∫ ω, S.recordCutObservationPolygon F H n ω t i ∂runLaw M.toSamplerData n) -
          recordCutCentre M F t i| < ε) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s t : ClockInterval H, ∀ i j,
      |population n * covariance (fun ω => S.recordCutObservationPolygon F H n ω s i)
        (fun ω => S.recordCutObservationPolygon F H n ω t j) (runLaw M.toSamplerData n) -
        oracleXiCov M c C κ s ((F i).test M s) t ((F j).test M t)| < ε) := by
  obtain ⟨Q,_,both⟩ := commonGaussianRecordCutPathLaw_with_moments M hc hcC κ hH F
  exact S.recordCutPolygon_bias_covariance_of_moments F hH Q (both S hS).polygonMoments

end ParticleReview
