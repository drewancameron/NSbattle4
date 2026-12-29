module

public import ParticleTimeFreeWindow
public import ParticleTimeFreeCost
public import ParticleTimeFreePower
import RecordDomination

/-! # Bounding the second moment in a finite window of large delays

A delay on the root-population scale above exp(2N) forces a completed
total below exp(-3 exp(N)). The initial miss cost is used once, at
exp(N). No cubic bound on the whole intermediate range is needed.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Real Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ} {c K p : ℝ}

private theorem free_log_grid (hδ : ∀ n, 0 < δ n) (n : ℕ) (ω : Noise M.toSamplerData n)
    (h : ¬ ∃ k, 3 * exp (population n) ≤
      -log (gridTotal (.gaussian M) M.likelihood n ω k)) :
    |log (normalizedRemainder M δ n ω) - log M.evidence| ≤
      (4 + |log M.evidence|) * exp (population n) := by
  let S := RefreshSchedule.gaussian M
  let k := S.stopIndex n ω (δ n)
  let T := gridTotal S M.likelihood n ω k
  let X := normalizedRemainder M δ n ω
  have ht : 0 < T := gridTotal_likelihood_pos S n ω k
  have hw : 0 < remainingWeight n 1 := exp_pos _
  have hb : remainingWeight n 1 * T ≤ X ∧ X < T := by
    have he : X = (1+δ n) * S.liveRemainder n ω k / δ n := by
      unfold X k S normalizedRemainder
      rw [RefreshSchedule.gaussian_stopIndex,RefreshSchedule.gaussian_liveRemainder]
    rw [he]
    exact stop_relative_bracket S (hδ n) n ω
  have hu : T ≤ 1 := (le_abs_self _).trans
    (abs_gridTotal _ (PositivePayoff.likelihood M).bounded n ω k)
  have hl : -log T < 3 * exp (population n) := lt_of_not_ge (fun hg => h ⟨k,hg⟩)
  have hlog := Real.log_le_log (mul_pos hw ht) hb.1
  rw [log_mul hw.ne' ht.ne', remainingWeight, log_exp,Nat.cast_one,neg_div] at hlog
  have hn : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have h1 : 1 ≤ exp (population n) := one_le_exp (zero_le_one.trans hn)
  refine (abs_sub (log X) _).trans ?_
  rw [abs_of_nonpos (log_nonpos ((mul_pos hw ht).trans_le hb.1).le (hb.2.le.trans hu))]
  unfold population at *
  linarith only [hl,hlog,one_div_le_one_div_of_le one_pos hn,h1,
    mul_le_mul_of_nonneg_left h1 (abs_nonneg (log M.evidence))]

variable (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))

include hδ hd ht

/-- A large late hit requires a very small completed total on the same stream. -/
theorem time_free_delay_subset :
    ∀ᶠ n in atTop, ∀ ω ∈ timeDelayEvent M δ t n,
      exp (2 * population n) < sqrt (population n) * |t n - firstHitTime M (δ n) n ω| →
      ∃ k, 3 * exp (population n) ≤ -log (gridTotal (.gaussian M) M.likelihood n ω k) := by
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  filter_upwards [time_delay_bound M hδ hd ht,
    ((tendsto_exp_div_pow_atTop 1).comp hN).eventually_ge_atTop
      (2 * (4 + |log M.evidence|))] with n he hc
  intro ω hω h
  by_contra hn
  have h1 : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp := zero_lt_one.trans_le h1
  have hr : sqrt (population n) ≤ population n :=
    sqrt_le_iff.mpr ⟨hp.le,le_self_pow₀ h1 (by decide)⟩
  have hu := (he ω hω).trans
    (mul_le_mul_of_nonneg_left (free_log_grid M hδ n ω hn) two_pos.le)
  apply h.not_ge
  refine (mul_le_mul hr hu (abs_nonneg _) hp.le).trans ?_
  simp only [Function.comp_apply,pow_one] at hc
  rw [two_mul (population n),exp_add]
  linarith only [mul_le_mul_of_nonneg_right ((le_div_iff₀ hp).mp hc) (exp_pos (population n)).le]

/-- The probability bound is uniform in the upper end of the window. -/
theorem time_free_window_prob (B : ℕ → ℝ) :
    ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real (timeDelayWindow M δ t 2 B n) ≤
      ((2 * 2^M.T) * M.prior.real {x | exp (population n) ≤ |log (M.likelihood x)|})^(n+2) +
        population n * exp (-(exp (population n)) / (2 * population n^2)) := by
  filter_upwards [time_free_delay_subset M hδ hd ht,time_free_total M] with n hn hu
  refine (measureReal_mono ?_).trans hu
  exact fun ω hw => hn ω hw.1 hw.2.1

/-- On the exceptional window, its upper end bounds the root-population
delay and therefore also the error on every smaller power scale. -/
theorem time_free_window_second (hp : p ≤ 1/2) (B : ℕ → ℝ) :
    ∀ᶠ n in atTop, (∫ ω, ((timeDelayWindow M δ t 2 B n).indicator (fun w =>
      (population n)^p * (t n - firstHitTime M (δ n) n w)) ω)^2 ∂runLaw M.toSamplerData n) ≤
      (B n)^2 * (((2 * 2^M.T) * M.prior.real
        {x | exp (population n) ≤ |log (M.likelihood x)|})^(n+2) +
        population n * exp (-(exp (population n)) / (2 * population n^2))) := by
  filter_upwards [time_free_window_prob M hδ hd ht B,time_scale_le hp] with n hn hs
  let W := timeDelayWindow M δ t 2 B n
  have hm := measurable_timeDelayWindow M δ t 2 B n
  have hi : MemLp (firstHitTime M (δ n) n) 2 (runLaw M.toSamplerData n) := by
    simpa using firstHitTime_memLp M (hδ n) n 2
  have hi' := ((((memLp_const (t n)).sub hi).const_mul ((population n)^p)).indicator
    hm.nullMeasurableSet).integrable_sq
  refine (integral_mono hi' ((integrable_const ((B n)^2)).indicator hm) ?_).trans ?_
  · intro ω
    by_cases h : ω ∈ W
    · simp only [W] at h
      simp only [indicator_of_mem h]
      apply sq_le_sq.mpr
      change |(population n)^p * (t n - firstHitTime M (δ n) n ω)| ≤ |B n|
      rw [abs_mul,abs_of_nonneg hs.1]
      exact (mul_le_mul_of_nonneg_right hs.2 (abs_nonneg _)).trans (h.2.2.trans (le_abs_self _))
    · simp only [W] at h
      simp only [indicator_of_notMem h,zero_pow (by decide : 2 ≠ 0),le_refl]
  · rw [integral_indicator_const _ hm,smul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left hn (sq_nonneg _)

/-- At a cutoff exp(c N log N + K N), a single prior tail estimate
suffices. In particular, no moment of the logarithm of a completed
total is assumed. -/
theorem time_free_window_vanish (hp : p ≤ 1/2) (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hprior : Tendsto (fun n => (population n)^(2*c) *
      M.prior.real {x | exp (population n) ≤ |log (M.likelihood x)|}) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, ((timeDelayWindow M δ t 2 (timeMeshBound c K) n).indicator (fun w =>
      (population n)^p * (t n - firstHitTime M (δ n) n w)) ω)^2 ∂runLaw M.toSamplerData n)
        atTop (𝓝 0) := by
  have h := (time_free_power_of_tail M K hprior).add (time_free_decay c K hc hK)
  simp only [add_zero,← mul_add] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => integral_nonneg (fun _ => sq_nonneg _))
    (time_free_window_second M hδ hd ht hp _)

end ParticleReview.Shrinking
