module

public import ParticleShrinkingLaw

/-! # The original sampler at a sequence of vanishing tolerances

The reported value is the total at the first strict hit, using the
actual decision and output types of the original statement. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter NestedSampling
open scoped Topology
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ : ℕ → ℝ}

theorem gaussian_stopping (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0)) :
    ∃ t : ℕ → ℝ,
      (∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)) ∧
      Tendsto (fun n => t n + Real.log (δ n)) atTop (𝓝 (-Real.log M.evidence)) ∧
      (∀ n ω, reportedEvidence M.toSamplerData n ω (δ n) = some (stoppedTotal M (hδ n) n ω)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ p : ℕ, 0 < p → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
        (runLaw M.toSamplerData n).real {ω |
          let k := stopIndex M.toSamplerData n ω (δ n)
          (ε ≤ |(k : ℝ) / population n - t n| ∨
           ε ≤ |remainingWeight n k / δ n - M.evidence| ∨
           ε ≤ |stoppedTotal M (hδ n) n ω - M.evidence|)} ≤
          C / Real.sqrt (population n)^p := by
  choose t ht hc _ using fun n => (PositivePayoff.likelihood M).crossing M (hδ n)
  refine ⟨t,fun n => ⟨ht n,?_⟩,centre_log M hδ hd ht hc,
    fun n => reportedEvidence_of_pos M (hδ n) n,fun ε he p hp => ?_⟩
  · have hi := centre_identity M (hδ n) (hc n)
    rw [eq_div_iff (show 0 < 1 + δ n from add_pos one_pos (hδ n)).ne'] at hi
    rw [← deadCentre_add_remainderCentre M (t n)] at hi
    linarith
  · have hs (n) (ω : Noise M.toSamplerData n) :
        total M.toSamplerData n ω (stopIndex M.toSamplerData n ω (δ n)) =
        stoppedTotal M (hδ n) n ω :=
      Option.some.inj ((reportedEvidence_of_hit _ _ _ _ (stopExists_of_pos M n ω (hδ n))).symm.trans
        (reportedEvidence_of_pos M (hδ n) n ω))
    simpa only [RefreshSchedule.gaussian_stopIndex, RefreshSchedule.gaussian_total, hs] using
      crossing_bound _ (RefreshSchedule.gaussian_reversible M) hδ hd ht hc he p hp

end ParticleReview.Shrinking
