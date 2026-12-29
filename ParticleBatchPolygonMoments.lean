module

public import ParticleBatchPolygonTightness
public import RefreshRecordCLT
public import RecordCutPathMoments
import all ParticlePathLaw
import all ParticleAdaptiveCutMoments

/-! # Moments of the vector of two-death record polygons

G5.65–68 on the closed logarithmic clock. The maximum over marks and
the time supremum precede integration on the joint row. Convergent
time tuples give uniform mean and two-time covariance limits. The
moment transfer assumes path convergence and Gaussian evaluations.
The assembly supplies both from ParticleBatchRecordPath. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set NestedSampling
namespace ParticleReview.Batch
variable {d a : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ}

theorem measurable_recordPathSup (n : ℕ) (f : Fin a → Point d → ℝ)
    (hf : ∀ i, Measurable (f i)) :
    Measurable (fun ω => pathSup H (fun t i => polygon S n ω t (f i))) := by
  let V (ω : Noise M n) := ContinuousMap.pi
    (fun i => fixedRecordPath S n (H := H) (f i) ω)
  have hv : Measurable V := continuous_pi_fixedPaths.measurable.comp
    (Measurable.of_eval fun i => measurable_fixedRecordPath S n (hf i))
  have he ω : pathSup H (fun t i => polygon S n ω t (f i)) = ‖V ω‖ :=
    (ContinuousMap.norm_eq_iSup_norm (V ω)).symm
  simp_rw [he]
  exact hv.norm

theorem recordPathSup_integral_pow (hrev : S.Reversible) (hH : 0 ≤ H)
    (f : Fin a → Point d → ℝ) (hf : ∀ i, Measurable (f i))
    (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) (p : ℕ) :
    let X := fun n ω => pathSup H (fun t i => polygon S n ω t (f i))
    ∃ B : ℝ, ∀ n, Integrable (fun ω => X n ω ^ p) (runLaw M n) ∧
      (∫ ω, X n ω ^ p ∂runLaw M n) ≤ B := by
  intro X
  rcases p.eq_zero_or_pos with rfl | hp
  · exact ⟨1,fun _ => by simp⟩
  obtain ⟨K,_,hK⟩ := fixedRecordPath_moment S hrev p hp hH
  choose B hB using bf
  refine ⟨(∑ i, K * B i)^p,fun n => ?_⟩
  let μ := runLaw M n
  let U i (ω : Noise M n) := ‖fixedRecordPath S n (H := H) (f i) ω‖
  have hm i : MemLp (U i) p μ := (hK n (hf i) (hB i)).1.norm
  have hs : MemLp (∑ i, U i) p μ := by
    simpa only [← Finset.sum_apply] using memLp_finsetSum Finset.univ (f := U) (fun i _ => hm i)
  have hX (ω) : 0 ≤ X n ω := Real.iSup_nonneg fun _ => norm_nonneg _
  have hx (ω) : ‖X n ω‖ ≤ (∑ i, U i) ω := by
    have hu (i) : 0 ≤ U i ω := norm_nonneg _
    have h0 : 0 ≤ ∑ i, U i ω := Finset.sum_nonneg fun i _ => hu i
    rw [Real.norm_of_nonneg (hX ω), Finset.sum_apply]
    refine Real.iSup_le (fun t => (pi_norm_le_iff_of_nonneg h0).mpr fun i => ?_) h0
    exact ((fixedRecordPath S n (H := H) (f i) ω).norm_coe_le_norm t).trans
      (Finset.single_le_sum (f := fun j => U j ω) (fun j _ => hu j) (Finset.mem_univ i))
  have hb : lpNorm (∑ i, U i) p μ ≤ ∑ i, K * B i := by
    refine (lpNorm_sum_le (fun i _ => hm i) (by exact_mod_cast hp : (1 : ENNReal) ≤ p)).trans
      (Finset.sum_le_sum fun i _ => ?_)
    obtain ⟨hm',hl⟩ := hK n (hf i) (hB i)
    exact (lpNorm_norm hm'.aestronglyMeasurable p).trans_le hl
  exact integral_nonneg_pow_bound hp hX
    (hs.mono' (measurable_recordPathSup S n f hf).aestronglyMeasurable (ae_of_all _ hx))
    ((lpNorm_mono_real hs hx).trans hb)

/-- Both moment families and uniform first and second moments follow
from convergence of the polygons to the stated continuous Gaussian law. -/
theorem recordPathMoments (hrev : S.Reversible) (hH : 0 ≤ H)
    (f : Fin a → Point d → ℝ) (hf : ∀ i, Measurable (f i))
    (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B)
    (Q : ProbabilityMeasure (LimitPaths H (Fin a)))
    (hQ : TendstoInDistribution (fun n ω => ContinuousMap.pi (fun i =>
      fixedRecordPath S n (H := H) (f i) ω)) atTop id (runLaw M) Q.toMeasure)
    (hL : ∀ (p : ℕ) (t : Fin p → ClockInterval H) (i : Fin p → Fin a),
      (Q.map (pathEvaluation t i)).toMeasure = multivariateGaussian 0 (S.xiCovMatrix t (f ∘ i))) :
    @ProjectedPathMoments a (Noise M) (fun n => inferInstanceAs (MeasurableSpace (Noise M n)))
      H (runLaw M) (fun n ω t i => polygon S n ω t (f i)) Q
      (fun s i t j => refreshXiCov M S.moves s (f i) t (f j)) := by
  let : ∀ n, MeasurableSpace (Noise M n) := fun n => inferInstance
  let K s i t j := refreshXiCov M S.moves s (f i) t (f j)
  let V n (ω : Noise M n) := ContinuousMap.pi
    (fun i => fixedRecordPath S n (H := H) (f i) ω)
  have hm n : Measurable (V n) := continuous_pi_fixedPaths.measurable.comp
    (Measurable.of_eval fun i => measurable_fixedRecordPath S n (hf i))
  obtain ⟨hz,hk⟩ := gaussian_path_moments (K := K) Q (fun _ t i =>
    ⟨S.xiCovMatrix_posSemidef hrev hH t (f ∘ i) (fun j => hf (i j)) (fun j => bf (i j)), hL _ t i⟩)
  exact projectedMoments_of_approximation hH (runLaw M) Q K hz hk
    (fun n ω t i => polygon S n ω t (f i))
    (fun n t => ContinuousMap.measurable_iff_eval.mp (hm n) t)
    (fun n ω => ⟨_,forall_mem_range.mpr (V n ω).norm_coe_le_norm⟩)
    (fun n => measurable_recordPathSup S n f hf) (recordPathSup_integral_pow S hrev hH f hf bf)
    V hQ hm (fun _ _ => 0) (fun _ => measurable_const) (fun _ => memLp_const (0:ℝ))
    (by simp) (fun n ω t => by change ‖V n ω t - V n ω t‖ ≤ 0; simp)

end ParticleReview.Batch
