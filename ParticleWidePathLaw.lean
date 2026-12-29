module

public import ParticleGrowingPolygonBias
public import RefreshRecordPathCLT
import all ParticlePathLaw
import all ParticleAdaptiveCutMoments

/-! # The Gaussian record law up to and including square-root widths

The centering polygon interpolates the deterministic grid record with
right-endpoint tests. The one-death sampler has the same limit. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set NestedSampling
open scoped Topology
namespace ParticleReview.Growing.Wide
variable {d a : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ}

theorem recordPathCLT (hrev : S.Reversible) (K : ∀ n, Width n)
    (hw : RootBound K) (hH : 0 ≤ H)
    (f : Fin a → Point d → ℝ) (hf : ∀ i, Measurable (f i))
    (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      (∀ (p : ℕ) (t : Fin p → ClockInterval H) (i : Fin p → Fin a),
        (Q.map (pathEvaluation t i)).toMeasure = multivariateGaussian 0 (S.xiCovMatrix t (f ∘ i))) ∧
      TendstoInDistribution (fun n ω => ContinuousMap.pi (fun i =>
        fixedRecordPath S (K n) (H := H) (f i) ω)) atTop id (fun n => runLaw M (K n)) Q.toMeasure ∧
      TendstoInDistribution (fun n ω => ContinuousMap.pi (fun i =>
        S.fixedRecordPath n hH (hf i) (bf i) ω)) atTop id (NestedSampling.runLaw M.toSamplerData) Q.toMeasure ∧
      @ProjectedPathMoments a (fun n => Noise M (K n)) (fun n => inferInstanceAs (MeasurableSpace (Noise M (K n))))
        H (fun n => runLaw M (K n)) (fun n ω t i => polygon S (K n) ω t (f i)) Q
        (fun s i t j => refreshXiCov M S.moves s (f i) t (f j)) := by
  let : ∀ n : ℕ, MeasurableSpace (Noise M (K n)) := fun n => inferInstance
  obtain ⟨Q,hQ,hL⟩ := fixedRecordPath_clt S hrev K hw hH f hf bf
  obtain ⟨P,hP,hL'⟩ := S.fixedRecordPath_clt_of_borel hrev hH f hf bf
  have he : P = Q := fixedPathLaw_ext hH fun p t i =>
    Subtype.ext ((hL' p t i).trans (hL p t i).symm)
  subst P
  exact ⟨Q,hL,hQ,hP,recordPathMoments S hrev K hw.fraction_tendsto hH f hf bf Q hQ hL⟩

end ParticleReview.Growing.Wide
