module

public import ParticleTimeMomentClock
public import ParticleTimeMomentCriterion
public import ParticleTimeMomentGap

/-! # Tail control and the sole exceptional event for stopping-time moments

The regular part uses the exponential clock and completed totals. It
requires no log moment. Given a weak law at population power p no
larger than min(1/2, 2b/d), this gives a criterion for its moments.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t a : ℕ → ℝ}

/-- The only remaining contribution is from times more than two units
later than the exact crossing. Square integrability is part of the test. -/
def NegligibleDelay (δ t a : ℕ → ℝ) : Prop :=
  let X := fun n ω => a n * (t n - firstHitTime M (δ n) n ω)
  let D := fun n => (timeDelayEvent M δ t n).indicator (X n)
  (∀ᶠ n in atTop, MemLp (D n) 2 (runLaw M.toSamplerData n)) ∧
    Tendsto (fun n => ∫ ω, (D n ω)^2 ∂runLaw M.toSamplerData n) atTop (𝓝 0)

variable (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
  (ha : ∀ᶠ n in atTop, 0 ≤ a n ∧ a n ≤ sqrt (population n))
  (hg : CubicTail (runLaw M.toSamplerData) (fun n ω => a n *
    |normalizedRemainder M δ n ω - fluidRemainder M δ t n ω|))

include hδ ht ha hg in
theorem time_regular_tail :
    CubicTail (runLaw M.toSamplerData) (fun n ω =>
      |(timeDelayEvent M δ t n)ᶜ.indicator (fun ω =>
        a n * (t n - firstHitTime M (δ n) n ω)) ω|) := by
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  refine ((hg.add (time_remainder_tail M hδ)).const_mul
    (show 0 < 3/M.evidence by positivity)).mono ?_
  filter_upwards [ha] with n hn
  intro ω
  have hp := hn.1
  by_cases h : ω ∈ timeDelayEvent M δ t n
  · rw [indicator_of_notMem (notMem_compl_iff.mpr h),abs_zero]
    positivity
  rw [indicator_of_mem (mem_compl h),abs_mul,abs_of_nonneg hp]
  refine (mul_le_mul_of_nonneg_left (time_near_bound M hδ ht n ω h) hp).trans ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hb := abs_sub_le (fluidRemainder M δ t n ω) (normalizedRemainder M δ n ω) M.evidence
  rw [abs_sub_comm (fluidRemainder M δ t n ω) (normalizedRemainder M δ n ω)] at hb
  refine (mul_le_mul_of_nonneg_left hb hp).trans ?_
  rw [mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hn.2 (abs_nonneg _))

include hδ hd ht ha hg in
theorem time_tail_of_log (hl : CubicTail (runLaw M.toSamplerData) (fun n ω =>
    sqrt (population n) * |log (normalizedRemainder M δ n ω) - log M.evidence|)) :
    CubicTail (runLaw M.toSamplerData) (fun n ω =>
      |a n * (t n - firstHitTime M (δ n) n ω)|) := by
  refine ((time_regular_tail M hδ ht ha hg).add (hl.const_mul two_pos)).mono ?_
  filter_upwards [ha,time_delay_bound M hδ hd ht] with n hn he
  intro ω
  by_cases h : ω ∈ timeDelayEvent M δ t n
  · apply le_add_of_nonneg_of_le (abs_nonneg _)
    rw [abs_mul,abs_of_nonneg hn.1,mul_left_comm 2]
    exact mul_le_mul hn.2 (he ω h) (abs_nonneg _) (sqrt_nonneg _)
  rw [indicator_of_mem (mem_compl h)]
  exact le_add_of_nonneg_right (by positivity)

section
variable {A : Type*} [MeasurableSpace A] {Q : Measure A} [IsProbabilityMeasure Q]
  {Y : A → ℝ} {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1/2) (hpeak : p ≤ peakExponent M)
  (hw : TendstoInDistribution (fun n ω => (population n)^p *
    (t n - firstHitTime M (δ n) n ω)) atTop Y (runLaw M.toSamplerData) Q)

include hp' in
theorem time_scale_le :
    ∀ᶠ n in atTop, 0 ≤ (population n)^p ∧ (population n)^p ≤ sqrt (population n) := by
  refine Eventually.of_forall fun n => ?_
  have hn : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [sqrt_eq_rpow]
  exact ⟨rpow_nonneg (zero_le_one.trans hn) _,rpow_le_rpow_of_exponent_le hn hp'⟩

include hδ hd ht hp hp' hpeak hw

/-- A necessary and sufficient condition on the late tail only. -/
theorem shrinking_time_moments_iff :
    TimeMoments (runLaw M.toSamplerData) (fun n ω => (population n)^p *
      (t n - firstHitTime M (δ n) n ω)) Q Y ↔
        NegligibleDelay M δ t (fun n => (population n)^p) :=
  time_moments_iff_exception hw
    (fun n => ((measurable_firstHitTime M (δ n) n).const_sub _).const_mul _)
    _ (measurable_timeDelayEvent M δ t) (timeDelayEvent_vanish M hδ hd ht)
    (time_regular_tail M hδ ht (time_scale_le hp') (time_fluidGap_tail M hδ hd ht hp hp' hpeak))

/-- The positive part of the actual advance always has converging moments.
It vanishes on the exceptional late event. -/
theorem shrinking_time_advance_moments :
    TimeMoments (runLaw M.toSamplerData) (fun n ω => max 0 ((population n)^p *
      (t n - firstHitTime M (δ n) n ω))) Q (fun z => max 0 (Y z)) := by
  have hc := time_regular_tail M hδ ht (time_scale_le hp')
    (time_fluidGap_tail M hδ hd ht hp hp' hpeak)
  have hb : CubicTail (runLaw M.toSamplerData) (fun n ω =>
      |max 0 ((population n)^p * (t n - firstHitTime M (δ n) n ω))|) := by
    refine hc.mono (Eventually.of_forall fun n ω => ?_)
    rw [abs_of_nonneg (le_max_left ..)]
    refine max_le (abs_nonneg _) ?_
    by_cases h : ω ∈ timeDelayEvent M δ t n
    · have he : t n + 2 < firstHitTime M (δ n) n ω := h
      exact (mul_nonpos_of_nonneg_of_nonpos (by unfold population; positivity)
        (show t n - firstHitTime M (δ n) n ω ≤ 0 by linarith only [he])).trans (abs_nonneg _)
    rw [indicator_of_mem (mem_compl h)]
    exact le_abs_self _
  obtain ⟨_,_,hb⟩ := hb
  exact time_moments_of_tail (hw.continuous_comp
    (show Continuous (fun x : ℝ => max 0 x) by fun_prop)) hb

end
end ParticleReview.Shrinking
