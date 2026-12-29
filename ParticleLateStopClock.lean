module

public import ParticleLateStopRemainder
public import StoppedPathDelta
import Mathlib.Analysis.Calculus.DSlope

/-! # Fluctuations of the strict stop with its physical live-mean correction

Measure the time difference as deterministic crossing minus observed time.
The log ratio of the observed live mean to its deterministic counterpart
isolates the contribution from the cloud at the stopping replacement.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ}

/-- An evidence-scale Gaussian fluctuation gives a log fluctuation with
the same variance after multiplying by the true evidence. -/
theorem stop_log_clt {Y : ∀ n, Noise M.toSamplerData n → ℝ}
    (hm : ∀ n, Measurable (Y n))
    (hc : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |Y n ω - M.evidence|}) atTop (𝓝 0))
    (h : TendstoInDistribution (fun n ω => Real.sqrt (population n) * (Y n ω - M.evidence))
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 (lateVariance M).toNNReal)) :
    TendstoInDistribution (fun n ω => Real.sqrt (population n) * M.evidence *
      (Real.log (Y n ω) - Real.log M.evidence))
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 (lateVariance M).toNNReal) := by
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  let g := dslope Real.log M.evidence
  have hg : ContinuousAt g M.evidence :=
    continuousAt_dslope_same.mpr (Real.differentiableAt_log hz.ne')
  have hs := continuous_comp_slutsky_rows (g := fun p : ℝ × ℝ => p.1 * (M.evidence * p.2))
    (c := g M.evidence) (by fun_prop) h
    (fun n => (measurable_logSlope M.evidence).comp (hm n)) (by
      intro ε hε
      obtain ⟨b,hb,hd⟩ := Metric.continuousAt_iff.mp hg ε hε
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hc b hb)
        (fun _ => bot_le)
      intro n
      apply measure_mono
      intro ω hω
      change ε ≤ |g (Y n ω) - g M.evidence| at hω
      change b ≤ |Y n ω - M.evidence|
      contrapose! hω
      rw [← Real.dist_eq]
      exact hd (by rwa [Real.dist_eq]))
  apply hs.congr
  · intro n
    apply ae_of_all
    intro ω
    simp only [Function.comp_apply]
    rw [← sub_smul_dslope Real.log M.evidence (Y n ω),smul_eq_mul]
    ring
  · apply ae_of_all
    intro ω
    simp [g,Real.deriv_log,hz.ne']

/-- Keep the exact replacement mean, including every tied label. -/
def stopMean (δ : ℕ → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  liveMean M.toSamplerData n ω (stopIndex M.toSamplerData n ω (δ n)) M.likelihood

theorem stopMean_pos (δ : ℕ → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    0 < stopMean M δ n ω := by
  unfold stopMean
  rw [← RefreshSchedule.gaussian_liveMean]
  exact liveMean_pos ..

theorem log_weight_time (hδ : ∀ n, 0 < δ n)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (n : ℕ) (ω : Noise M.toSamplerData n) {u : ℝ} (hu : 0 < u) :
    Real.log ((1+δ n) * (remainingWeight n (stopIndex M.toSamplerData n ω (δ n)) * u) / δ n) -
      Real.log M.evidence =
      t n - firstHitTime M (δ n) n ω + Real.log (u / fluidLiveMean M (t n) M.likelihood) := by
  have hd := hδ n
  have hp : 0 < 1 + δ n := by positivity
  have hr : 0 < r (t n) := Real.exp_pos _
  have hm : 0 < fluidLiveMean M (t n) M.likelihood :=
    div_pos (remainderCentre_pos M (ht n).1.le) hr
  have hz : (1+δ n) * (r (t n) * fluidLiveMean M (t n) M.likelihood) / δ n = M.evidence :=
    (div_eq_iff hd.ne').mpr (by
      rw [mul_comm M.evidence]
      exact sub_eq_zero.mp ((likelihood_gap_eq M _ _).mpr (ht n).2))
  have hw : 0 < remainingWeight n (stopIndex M.toSamplerData n ω (δ n)) := Real.exp_pos _
  rw [← hz, Real.log_div (mul_pos hp (mul_pos hw hu)).ne' hd.ne',
    Real.log_div (mul_pos hp (mul_pos hr hm)).ne' hd.ne',
    Real.log_mul hp.ne' (mul_pos hw hu).ne', Real.log_mul hp.ne' (mul_pos hr hm).ne',
    Real.log_mul hw.ne' hu.ne', Real.log_mul hr.ne' hm.ne', Real.log_div hu.ne' hm.ne',
    remainingWeight,r, Real.log_exp, Real.log_exp, firstHitTime,population]
  ring

/-- Universal time fluctuation after removing the physical live-mean
term. The correction is exact before passing to the limit. -/
theorem shrinking_time_corrected_all (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)) :
    let D := fun n ω => t n - firstHitTime M (δ n) n ω +
      Real.log (stopMean M δ n ω / fluidLiveMean M (t n) M.likelihood)
    let K := fun n ω => stopIndex M.toSamplerData n ω (δ n)
    TendstoInDistribution (fun n ω => Real.sqrt (population n) * M.evidence * D n ω)
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 (lateVariance M).toNNReal) ∧
    TendstoInDistribution (fun n ω => normalizedRemainder M δ n ω * D n ω /
      g3EvidenceSE M n (K n ω) ω) atTop id (runLaw M.toSamplerData) (gaussianReal 0 1) := by
  intro D K
  have he (n) (ω : Noise M.toSamplerData n) :
      D n ω = Real.log (normalizedRemainder M δ n ω) - Real.log M.evidence :=
    (log_weight_time M hδ ht n ω (stopMean_pos M δ n ω)).symm
  simp_rw [he]
  have h := normalizedRemainder_approx M hδ hd
  exact ⟨stop_log_clt M h.1 h.evidence_lln h.evidence.1,
    h.evidence_logPivot (fun _ => measurable_stopIndex ..) (gaussian_late_stop M hδ hd)⟩

end ParticleReview.Shrinking
