module

public import ParticleTimeFreeLog
public import ParticleTimeHoldMesh
import InitialObservationCLT

/-! # Isolating the delay range between two deterministic bounds

For every fixed exponential in the population, the lower part is
controlled under the original assumptions. The upper end can be set
using any available tail bound on the number of events. Keep the actual
hit in both pieces, with the same exact crossing and the same row law.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Real Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ}

/-- A late hit whose root-population delay is in (exp(aN), B]. -/
def timeDelayWindow (δ t : ℕ → ℝ) (a : ℝ) (B : ℕ → ℝ) (n : ℕ) :
    Set (Noise M.toSamplerData n) :=
  timeDelayEvent M δ t n ∩ {ω | sqrt (population n) * |t n - firstHitTime M (δ n) n ω|
    ∈ Ioc (exp (a * population n)) (B n)}

theorem measurable_timeDelayWindow (δ t : ℕ → ℝ) (a : ℝ) (B : ℕ → ℝ) (n : ℕ) :
    MeasurableSet (timeDelayWindow M δ t a B n) :=
  (measurable_timeDelayEvent M δ t n).inter
    (((continuous_abs.measurable.comp ((measurable_firstHitTime M (δ n) n).const_sub (t n))).const_mul
      (sqrt (population n))) measurableSet_Ioc)

theorem timeDelayWindow_vanish (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (a : ℝ) (B : ℕ → ℝ) :
    Tendsto (fun n => runLaw M.toSamplerData n (timeDelayWindow M δ t a B n)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (timeDelayEvent_vanish M hδ hd ht)
    (fun _ => bot_le) (fun _ => measure_mono inter_subset_left)

private theorem free_log_clip (hδ : ∀ n, 0 < δ n) (a : ℝ) :
    CubicTail (runLaw M.toSamplerData) (fun n ω => min (exp (a * population n))
      (sqrt (population n) * |log (normalizedRemainder M δ n ω) - log M.evidence|)) := by
  obtain ⟨C,hC,h⟩ := time_free_log M hδ a
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with n hn
  intro y hy
  by_cases hu : y ≤ exp (a * population n)
  · refine (measureReal_mono ?_).trans (hn y hy hu)
    intro ω hw
    simp only [mem_ofPred_eq,le_min_iff] at hw ⊢
    exact hw.2
  have hzero : {ω | y ≤ min (exp (a * population n))
      (sqrt (population n) * |log (normalizedRemainder M δ n ω) - log M.evidence|)} = ∅ :=
    eq_empty_of_forall_notMem (fun _ hw => hu (le_min_iff.mp hw).1)
  rw [hzero,measureReal_empty]
  have := zero_lt_one.trans_le hy
  positivity

private theorem free_far_part {B : ℕ → ℝ}
    (hB : ∀ᶠ n in atTop, ∀ y : ℝ, B n ≤ y → (runLaw M.toSamplerData n).real
      {ω | y ≤ (stopIndex M.toSamplerData n ω (δ n):ℝ)} ≤ 1/y^3) :
    CubicTail (runLaw M.toSamplerData) (fun n ω =>
      if B n ≤ (stopIndex M.toSamplerData n ω (δ n):ℝ) then
        (stopIndex M.toSamplerData n ω (δ n):ℝ) else 0) := by
  refine ⟨1,one_pos,?_⟩
  filter_upwards [hB] with n hn
  intro y hy
  have hp := zero_lt_one.trans_le hy
  refine (measureReal_mono ?_).trans ((hn (max (B n) y) (le_max_left ..)).trans
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hp.le (le_max_right ..) 3)))
  intro ω hw
  simp only [mem_ofPred_eq] at hw ⊢
  split at hw
  · exact max_le (by assumption) hw
  · exact (hp.not_ge hw).elim

variable {A : Type*} [MeasurableSpace A] {Q : Measure A} [IsProbabilityMeasure Q]
  {Y : A → ℝ} {p : ℝ} {B : ℕ → ℝ}
  (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
  (hp : 0 < p) (hp' : p ≤ 1/2) (hpeak : p ≤ peakExponent M)
  (hB : ∀ᶠ n in atTop, ∀ y : ℝ, B n ≤ y → (runLaw M.toSamplerData n).real
    {ω | y ≤ (stopIndex M.toSamplerData n ω (δ n):ℝ)} ≤ 1/y^3)
  (hw : TendstoInDistribution (fun n ω => (population n)^p *
    (t n - firstHitTime M (δ n) n ω)) atTop Y (runLaw M.toSamplerData) Q)

include hδ hd ht hp hp' hpeak hB

/-- The original time error has a cubic tail outside the indicated window. -/
theorem time_free_window_tail (a : ℝ) :
    CubicTail (runLaw M.toSamplerData) (fun n ω =>
      |(timeDelayWindow M δ t a B n)ᶜ.indicator (fun w =>
        (population n)^p * (t n - firstHitTime M (δ n) n w)) ω|) := by
  have hr := time_regular_tail M hδ ht (time_scale_le hp')
    (time_fluidGap_tail M hδ hd ht hp hp' hpeak)
  refine ((hr.add ((free_log_clip M hδ a).const_mul two_pos)).add (free_far_part M hB)).mono ?_
  filter_upwards [time_delay_bound M hδ hd ht,time_scale_le hp'] with n he hs
  intro ω
  have hf : 0 ≤ if B n ≤ (stopIndex M.toSamplerData n ω (δ n):ℝ)
      then (stopIndex M.toSamplerData n ω (δ n):ℝ) else 0 := by split <;> positivity
  have hl : 0 ≤ 2 * min (exp (a * population n))
      (sqrt (population n) * |log (normalizedRemainder M δ n ω) - log M.evidence|) := by positivity
  by_cases h : ω ∈ timeDelayWindow M δ t a B n
  · rw [indicator_of_notMem (notMem_compl_iff.mpr h),abs_zero]
    exact add_nonneg (add_nonneg (abs_nonneg _) hl) hf
  rw [indicator_of_mem (mem_compl h)]
  by_cases hd' : ω ∈ timeDelayEvent M δ t n
  · rw [abs_mul,abs_of_nonneg hs.1]
    refine (mul_le_mul_of_nonneg_right hs.2 (abs_nonneg _)).trans ?_
    rcases le_or_gt (sqrt (population n) * |t n - firstHitTime M (δ n) n ω|)
      (exp (a * population n)) with hu|hu
    · refine le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (abs_nonneg _) ?_) hf
      rw [mul_min_of_nonneg _ _ two_pos.le]
      apply le_min (hu.trans (by linarith only [exp_pos (a * population n)]))
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (he ω hd') (sqrt_nonneg _)
    · have hu' : B n < sqrt (population n) * |t n - firstHitTime M (δ n) n ω| :=
        lt_of_not_ge fun hg => h ⟨hd',hu,hg⟩
      have hN : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
      have htime : t n + 2 < firstHitTime M (δ n) n ω := hd'
      have hk : sqrt (population n) * |t n - firstHitTime M (δ n) n ω| ≤
          (stopIndex M.toSamplerData n ω (δ n):ℝ) := by
        have hroot : sqrt (population n) ≤ population n :=
          sqrt_le_iff.mpr ⟨zero_le_one.trans hN,le_self_pow₀ hN (by decide)⟩
        rw [abs_of_nonpos (by linarith : t n - firstHitTime M (δ n) n ω ≤ 0)]
        refine (mul_le_mul hroot (by linarith [(ht n).1] :
          -(t n - firstHitTime M (δ n) n ω) ≤ firstHitTime M (δ n) n ω)
          (by linarith) (by linarith)).trans_eq ?_
        exact mul_div_cancel₀ _ (by linarith : population n ≠ 0)
      rw [ite_eq_left (hu'.le.trans hk)]
      exact le_add_of_nonneg_of_le (add_nonneg (abs_nonneg _) hl) hk
  rw [indicator_of_mem (mem_compl hd')]
  exact (le_add_of_nonneg_right hl).trans (le_add_of_nonneg_right hf)

include hw

/-- Zeroing only the exceptional window preserves the limiting moments. -/
theorem time_moments_off_window (a : ℝ) :
    TimeMoments (runLaw M.toSamplerData) (fun n =>
      (timeDelayWindow M δ t a B n)ᶜ.indicator (fun ω =>
        (population n)^p * (t n - firstHitTime M (δ n) n ω))) Q Y := by
  obtain ⟨_,_,h⟩ := time_free_window_tail M hδ hd ht hp hp' hpeak hB a
  refine time_moments_of_tail (tendstoInDistribution_of_row_perturbation hw
    (fun n => (((measurable_firstHitTime M (δ n) n).const_sub _).const_mul _).indicator
      (measurable_timeDelayWindow M δ t a B n).compl)
    (fun n => ((measurable_firstHitTime M (δ n) n).const_sub _).const_mul _) ?_) h
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (timeDelayWindow_vanish M hδ hd ht a B) (fun _ => bot_le) (fun n => measure_mono ?_)
  intro ω hω
  by_contra hb
  simp only [mem_ofPred_eq,indicator_of_mem (mem_compl hb),sub_self,norm_zero] at hω
  exact hε.not_ge hω

/-- Both moments of the unmodified time converge exactly when the contribution
of the bounded interval of late hits vanishes. -/
theorem time_moments_iff_window (a : ℝ) :
    TimeMoments (runLaw M.toSamplerData) (fun n ω => (population n)^p *
      (t n - firstHitTime M (δ n) n ω)) Q Y ↔
    Tendsto (fun n => ∫ ω, ((timeDelayWindow M δ t a B n).indicator (fun w =>
      (population n)^p * (t n - firstHitTime M (δ n) n w)) ω)^2 ∂runLaw M.toSamplerData n)
        atTop (𝓝 0) := by
  refine (time_moments_iff_exception hw
    (fun n => ((measurable_firstHitTime M (δ n) n).const_sub _).const_mul _)
    _ (measurable_timeDelayWindow M δ t a B) (timeDelayWindow_vanish M hδ hd ht a B)
    (time_free_window_tail M hδ hd ht hp hp' hpeak hB a)).trans ?_
  refine and_iff_right (Eventually.of_forall fun n => ?_)
  have hi : MemLp (firstHitTime M (δ n) n) 2 (runLaw M.toSamplerData n) := by
    simpa using firstHitTime_memLp M (hδ n) n 2
  exact (((memLp_const (t n)).sub hi).const_mul _).indicator
    (measurable_timeDelayWindow M δ t a B n).nullMeasurableSet

end ParticleReview.Shrinking
