module

public import ParticleAdaptivePath
public import ParticleAdaptiveRawTransfer

/-! # Transfer of the uniform fixed-record limit

G2T.7 interpolates the historical measure before evaluating a fixed test.
The centred process uses the fluid centre at the observation time itself.
Agreement through H transfers the G4.68 weak limit of these continuous paths. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NestedSampling
open scoped Topology
namespace ParticleReview.AdaptiveRule
variable {d a : ℕ} {M : Model d} {H : ℝ}

theorem fixedRecordPath_of_agreement (Y : AdaptiveRule M) (hH : 0 ≤ H)
    (f : Fin a → Point d → ℝ) (hf : ∀ i, Measurable (f i))
    (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B)
    {X : AdaptiveRule M} {Q : ProbabilityMeasure (LimitPaths H (Fin a))}
    (h : TendstoInDistribution (fun n ω => ContinuousMap.pi (fun i =>
      X.fixedRecordPath n hH (hf i) (bf i) ω)) atTop id (runLaw M.toSamplerData) Q.toMeasure)
    {B : ∀ n, Set (Noise M.toSamplerData n)} (hm : ∀ n, MeasurableSet (B n))
    (ht : Tendsto (fun n => (runLaw M.toSamplerData n).real (B n)) atTop (𝓝 0))
    (he : ∀ n ω, ω ∉ B n → ∀ t ∈ Icc 0 H, ∀ g : Point d → ℝ,
      Y.recordAt n ω t g = X.recordAt n ω t g) :
    TendstoInDistribution (fun n ω => ContinuousMap.pi (fun i =>
      Y.fixedRecordPath n hH (hf i) (bf i) ω)) atTop id (runLaw M.toSamplerData) Q.toMeasure := by
  refine tendstoInDistribution_of_agreement h ?_ hm ht ?_
  · exact fun n => ContinuousMap.measurable_iff_eval.mpr fun t =>
      Measurable.of_eval fun i => ContinuousMap.measurable_iff_eval.mp
        (Y.measurable_fixedRecordPath n hH (hf i) (bf i)) t
  · intro n
    refine ae_of_all _ fun ω hb => ContinuousMap.ext fun t => funext fun i => ?_
    change Y.centeredRecord n ω t (f i) = X.centeredRecord n ω t (f i)
    rw [centeredRecord,centeredRecord,he n ω hb t t.2]

end ParticleReview.AdaptiveRule
