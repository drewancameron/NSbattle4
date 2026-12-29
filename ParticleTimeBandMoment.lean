module

public import ParticleTimeBandMomentDelay
import all ParticleLateStopGap

/-! # Actual stopping-time moments on the finer scale above the mesh

For p at most both the peak exponent and one half, the scale is
√N times the exact crossing mass to the power 1/2 − p. The regular
event uses the weighted fluid gap. The late event uses a separate
root-population bound, so no transfer from a smaller scale is needed.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ} {ρ p : ℝ}
  (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
  (hr : 0 < ρ) (hlow : ∀ᶠ n in atTop, ρ ≤ population n * δ n)
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
  (hp : 0 < p) (hp' : p ≤ 1/2) (hpeak : p ≤ peakExponent M)

private theorem scale_le_root (ht : ∀ n, 0 < t n) (hp' : p ≤ 1/2) :
    ∀ᶠ n in atTop, 0 ≤ sqrt (population n) * r (t n)^(1/2-p) ∧
      sqrt (population n) * r (t n)^(1/2-p) ≤ sqrt (population n) := by
  refine Eventually.of_forall fun n => ⟨mul_nonneg (sqrt_nonneg _)
    (rpow_nonneg (exp_nonneg _) _),mul_le_of_le_one_right (sqrt_nonneg _) ?_⟩
  exact rpow_le_one (exp_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr (ht n).le))
    (sub_nonneg.mpr hp')

include hδ hd ht hp hp' hpeak

/-- On the complement of the delay event, the finer scale has a cubic
tail for every shrinking tolerance, without a lower mesh bound. -/
theorem time_band_regular_tail :
    CubicTail (runLaw M.toSamplerData) (fun n ω =>
      |(timeDelayEvent M δ t n)ᶜ.indicator (fun w =>
        sqrt (population n) * r (t n)^(1/2-p) * (t n - firstHitTime M (δ n) n w)) ω|) := by
  refine time_regular_tail M hδ ht (scale_le_root (fun n => (ht n).1) hp') ?_
  refine ((time_fluidGap_weighted_tail M hδ hd ht hp hp' hpeak).const_mul
    (rpow_pos_of_pos two_pos (1/2-p))).mono ?_
  filter_upwards [crossing_le_twice M hδ hd ht] with n hn
  intro ω
  have h := hδ n
  have hr' : r (t n) ≤ 2 * max (δ n) (1 / population n) := hn.trans
    (mul_le_mul_of_nonneg_left ((div_le_self h.le (le_add_of_nonneg_right h.le)).trans
      (le_max_left ..)) zero_le_two)
  have hpow := rpow_le_rpow (exp_nonneg _) hr' (sub_nonneg.mpr hp')
  rw [mul_rpow zero_le_two (h.le.trans (le_max_left ..))] at hpow
  rw [← mul_assoc,← mul_assoc, mul_comm (sqrt (population n))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (sqrt_nonneg _)) (abs_nonneg _)

include hr hlow

/-- A weak law at the exact crossing transfers to the mean, second
moment and actual variance on the finer scale. -/
theorem above_time_band_transfer_model
    {A : Type*} [MeasurableSpace A] {Q : Measure A} [IsProbabilityMeasure Q] {Y : A → ℝ}
    (hw : TendstoInDistribution (fun n ω => sqrt (population n) * r (t n)^(1/2-p) *
      (t n - firstHitTime M (δ n) n ω)) atTop Y (runLaw M.toSamplerData) Q) :
    TimeMoments (runLaw M.toSamplerData) (fun n ω => sqrt (population n) * r (t n)^(1/2-p) *
      (t n - firstHitTime M (δ n) n ω)) Q Y := by
  refine (time_moments_iff_exception hw
    (fun n => ((measurable_firstHitTime M (δ n) n).const_sub _).const_mul _)
    _ (measurable_timeDelayEvent M δ t) (timeDelayEvent_vanish M hδ hd ht)
    (time_band_regular_tail M hδ hd ht hp hp' hpeak)).mpr ?_
  exact above_time_scaled_delay_model M hδ hd hr hlow ht (scale_le_root (fun n => (ht n).1) hp')

/-- Event form of uniform integrability of the squares, without any
weak limit assumption and allowing oscillating ratios. -/
theorem above_time_band_uniform_model {ε : ℝ} (he : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ n, ∀ E : Set (Noise M.toSamplerData n), MeasurableSet E →
      (∫ ω in E, (sqrt (population n) * r (t n)^(1/2-p) *
        (t n - firstHitTime M (δ n) n ω))^2 ∂runLaw M.toSamplerData n) ≤
          ε + D * (runLaw M.toSamplerData n).real E := by
  refine time_uniform_of_window ?_ _ (measurable_timeDelayEvent M δ t)
    (time_band_regular_tail M hδ hd ht hp hp' hpeak)
    (above_time_scaled_delay_model M hδ hd hr hlow ht (scale_le_root (fun n => (ht n).1) hp')).2 he
  intro n
  have hi : MemLp (firstHitTime M (δ n) n) 2 (runLaw M.toSamplerData n) := by
    simpa using firstHitTime_memLp M (hδ n) n 2
  exact ((memLp_const (t n)).sub hi).const_mul _

end ParticleReview.Shrinking
