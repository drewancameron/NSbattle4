module

public import ParticleGrowingPolygonBias
public import RefreshRecordPathCLT
import all ParticlePathLaw
import all ParticleAdaptiveCutMoments

/-! # One continuous Gaussian record law for single and growing batches

On the logarithmic mesh the discrete center or the continuous fluid
center gives the same weak limit and all mixed moments. The comparison
with the single-death sampler is in law, using each sampler's own rows.
The finite lists and horizon are fixed before the population limit. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set NestedSampling
open scoped Topology
namespace ParticleReview.Growing
variable {d a : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ}

private theorem fluid_sup_moment (hrev : S.Reversible) (K : ∀ n, Width n)
    (hw : Tendsto (fun n => (width (K n) : ℝ) / Real.sqrt (population n)) atTop (𝓝 0)) (hH : 0 ≤ H)
    (f : Fin a → Point d → ℝ) (hf : ∀ i, Measurable (f i))
    (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) (p : ℕ) :
    let X := fun n ω => pathSup H (fun t i => fluidPolygon S (K n) ω t (f i))
    ∃ B : ℝ, ∀ n, Integrable (fun ω => X n ω ^ p) (runLaw M (K n)) ∧
      (∫ ω, X n ω ^ p ∂runLaw M (K n)) ≤ B := by
  intro X
  let V n (ω : Noise M (K n)) := ContinuousMap.pi
    (fun i => fluidRecordPath S (K n) (H := H) (hf i) (bf i) ω)
  let W n (ω : Noise M (K n)) := ContinuousMap.pi
    (fun i => fixedRecordPath S (K n) (H := H) (f i) ω)
  let ξ n := Classical.choice (nonempty_of_isProbabilityMeasure (runLaw M (K n)))
  let b n := ‖V n (ξ n) - W n (ξ n)‖
  have hb : Tendsto b atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [fluidRecordPath_gap_uniform S K hw H f hf bf hε] with n hn
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
    exact hn (ξ n)
  obtain ⟨D,hD⟩ := hb.bddAbove_range
  have hdiff n ω : ‖V n ω - W n ω‖ ≤ D := by
    have he : V n ω - W n ω = V n (ξ n) - W n (ξ n) := by
      ext t i
      change fluidPolygon S (K n) ω t (f i) - polygon S (K n) ω t (f i) =
        fluidPolygon S (K n) (ξ n) t (f i) - polygon S (K n) (ξ n) t (f i)
      rw [fluidPolygon_sub_polygon, fluidPolygon_sub_polygon]
    rw [he]
    exact hD (mem_range_self n)
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hdiff 0 (ξ 0))
  obtain ⟨B,hB⟩ := recordPathSup_integral_pow S hrev K (fraction_tendsto K hw) hH f hf bf p
  refine ⟨2^p*(D^p+B), fun n => ?_⟩
  let μ := runLaw M (K n)
  have hm : Measurable (V n) := continuous_pi_fixedPaths.measurable.comp
    (Measurable.of_eval fun i => measurable_fluidRecordPath S (K n) (hf i) (bf i))
  have he (ω) : X n ω = ‖V n ω‖ := (ContinuousMap.norm_eq_iSup_norm (V n ω)).symm
  have hnorm (ω) : pathSup H (fun t i => polygon S (K n) ω t (f i)) = ‖W n ω‖ :=
    (ContinuousMap.norm_eq_iSup_norm (W n ω)).symm
  obtain ⟨hi,hl⟩ := hB n
  simp_rw [hnorm] at hi hl
  simp_rw [he]
  have hi' : Integrable (fun ω => 2^p*(D^p + ‖W n ω‖^p)) μ :=
    ((integrable_const _).add hi).const_mul _
  have hle (ω) : ‖V n ω‖^p ≤ 2^p*(D^p + ‖W n ω‖^p) := by
    have hv := (norm_le_norm_sub_add (V n ω) (W n ω)).trans (add_le_add (hdiff n ω) le_rfl)
    rcases le_total D ‖W n ω‖ with h|h
    · apply (pow_le_pow_left₀ (norm_nonneg _) (hv.trans (by linarith : D + ‖W n ω‖ ≤ 2*‖W n ω‖)) p).trans
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
    · apply (pow_le_pow_left₀ (norm_nonneg _) (hv.trans (by linarith : D + ‖W n ω‖ ≤ 2*D)) p).trans
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hv := hi'.mono' (hm.norm.pow_const p).aestronglyMeasurable
    (ae_of_all _ fun ω => (Real.norm_of_nonneg (by positivity)).trans_le (hle ω))
  refine ⟨hv, (integral_mono hv hi' hle).trans ?_⟩
  rw [integral_const_mul,integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hl) (by positivity)

/-- Both normalizations on the batch law have all the projected path
moments. The same witness is the one-death record limit. -/
theorem recordPathCLT (hrev : S.Reversible) (K : ∀ n, Width n)
    (hw : Tendsto (fun n => (width (K n) : ℝ) / Real.sqrt (population n)) atTop (𝓝 0)) (hH : 0 ≤ H)
    (f : Fin a → Point d → ℝ) (hf : ∀ i, Measurable (f i))
    (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      (∀ (p : ℕ) (t : Fin p → ClockInterval H) (i : Fin p → Fin a),
        (Q.map (pathEvaluation t i)).toMeasure = multivariateGaussian 0 (S.xiCovMatrix t (f ∘ i))) ∧
      TendstoInDistribution (fun n ω => ContinuousMap.pi (fun i =>
        fixedRecordPath S (K n) (H := H) (f i) ω)) atTop id (fun n => runLaw M (K n)) Q.toMeasure ∧
      TendstoInDistribution (fun n ω => ContinuousMap.pi (fun i =>
        fluidRecordPath S (K n) (H := H) (hf i) (bf i) ω)) atTop id (fun n => runLaw M (K n)) Q.toMeasure ∧
      TendstoInDistribution (fun n ω => ContinuousMap.pi (fun i =>
        S.fixedRecordPath n hH (hf i) (bf i) ω)) atTop id (NestedSampling.runLaw M.toSamplerData) Q.toMeasure ∧
      @ProjectedPathMoments a (fun n => Noise M (K n)) (fun n => inferInstanceAs (MeasurableSpace (Noise M (K n))))
        H (fun n => runLaw M (K n)) (fun n ω t i => polygon S (K n) ω t (f i)) Q
        (fun s i t j => refreshXiCov M S.moves s (f i) t (f j)) ∧
      @ProjectedPathMoments a (fun n => Noise M (K n)) (fun n => inferInstanceAs (MeasurableSpace (Noise M (K n))))
        H (fun n => runLaw M (K n)) (fun n ω t i => fluidPolygon S (K n) ω t (f i)) Q
        (fun s i t j => refreshXiCov M S.moves s (f i) t (f j)) := by
  let : ∀ n : ℕ, MeasurableSpace (Noise M (K n)) := fun n => inferInstance
  obtain ⟨Q,hQ,hL⟩ := fixedRecordPath_clt S hrev K hw hH f hf bf
  obtain ⟨P,hP,hL'⟩ := S.fixedRecordPath_clt_of_borel hrev hH f hf bf
  have he : P = Q := fixedPathLaw_ext hH fun p t i =>
    Subtype.ext ((hL' p t i).trans (hL p t i).symm)
  subst P
  have hV := fluidRecordPath_limit S K hw f hf bf Q hQ
  refine ⟨Q,hL,hQ,hV,hP,recordPathMoments S hrev K (fraction_tendsto K hw) hH f hf bf Q hQ hL,?_⟩
  let Vcov s i t j := refreshXiCov M S.moves s (f i) t (f j)
  let V n (ω : Noise M (K n)) := ContinuousMap.pi
    (fun i => fluidRecordPath S (K n) (H := H) (hf i) (bf i) ω)
  have hm n : Measurable (V n) := continuous_pi_fixedPaths.measurable.comp
    (Measurable.of_eval fun i => measurable_fluidRecordPath S (K n) (hf i) (bf i))
  obtain ⟨hz,hk⟩ := gaussian_path_moments (K := Vcov) Q (fun _ t i =>
    ⟨S.xiCovMatrix_posSemidef hrev hH t (f ∘ i) (fun j => hf (i j)) (fun j => bf (i j)), hL _ t i⟩)
  refine projectedMoments_of_approximation hH (fun n => runLaw M (K n)) Q Vcov hz hk
    (fun n ω t i => fluidPolygon S (K n) ω t (f i))
    (fun n t => ContinuousMap.measurable_iff_eval.mp (hm n) t)
    (fun n ω => ⟨_,forall_mem_range.mpr (V n ω).norm_coe_le_norm⟩)
    (fun n => ?_) (fluid_sup_moment S hrev K hw hH f hf bf)
    V hV hm (fun _ _ => 0) (fun _ => measurable_const) (fun _ => memLp_const (0:ℝ))
    (by simp) (fun n ω t => by change ‖V n ω t - V n ω t‖ ≤ 0; simp)
  have he ω : pathSup H (fun t i => fluidPolygon S (K n) ω t (f i)) = ‖V n ω‖ :=
    (ContinuousMap.norm_eq_iSup_norm (V n ω)).symm
  simp_rw [he]
  exact (hm n).norm

end ParticleReview.Growing
