module

public import ParticleTimeMomentTail
public import ParticleLateStopFluid
public import ParticleLateStopClock
public import ParticleShrinkingGaussian

/-! # Where the physical time can lose a moment

With the deterministic live mean substituted at the actual hit, the
normalized remainder is exactly Z times exp(t − K/N). Its fluctuations
therefore control the clock whenever K/N ≤ t + 2. On the remaining
event the log of the observed normalized remainder controls the delay.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ}

def timeDelayEvent (δ t : ℕ → ℝ) (n : ℕ) : Set (Noise M.toSamplerData n) :=
  {ω | t n + 2 < firstHitTime M (δ n) n ω}

theorem measurable_timeDelayEvent (δ t : ℕ → ℝ) (n : ℕ) :
    MeasurableSet (timeDelayEvent M δ t n) :=
  measurableSet_lt measurable_const (measurable_firstHitTime M (δ n) n)

variable (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))

include hδ ht in
theorem time_fluid_identity (n : ℕ) (ω : Noise M.toSamplerData n) :
    exp (t n - firstHitTime M (δ n) n ω) * M.evidence = fluidRemainder M δ t n ω := by
  have hm : 0 < fluidLiveMean M (t n) M.likelihood :=
    div_pos (remainderCentre_pos M (ht n).1.le) (Real.exp_pos _)
  have h := log_weight_time M hδ ht n ω hm
  rw [div_self hm.ne',log_one,add_zero] at h
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  have hw : 0 < remainingWeight n (stopIndex M.toSamplerData n ω (δ n)) := exp_pos _
  have hdn := hδ n
  have hf : 0 < fluidRemainder M δ t n ω := by unfold fluidRemainder; positivity
  rw [← h,exp_sub,exp_log hz,div_mul_cancel₀ _ hz.ne']
  exact exp_log hf

private theorem time_near_exp {u : ℝ} (hu : -2 ≤ u) : |u| ≤ 3 * |exp u - 1| := by
  rcases le_total 0 u with h | h
  · rw [abs_of_nonneg h]
    linarith only [h,add_one_le_exp u,le_abs_self (exp u - 1)]
  have h₁ := mul_le_mul_of_nonneg_right (add_one_le_exp (-u)) (exp_pos u).le
  rw [← exp_add,neg_add_cancel,exp_zero] at h₁
  have h₂ := mul_nonneg (show 0 ≤ u + 2 by linarith only [hu])
    (sub_nonneg.mpr (exp_le_one_iff.mpr h))
  rw [abs_of_nonpos h]
  linarith only [h₁,h₂,neg_le_abs (exp u - 1)]

include hδ ht in
theorem time_near_bound (n : ℕ) (ω : Noise M.toSamplerData n)
    (h : ω ∉ timeDelayEvent M δ t n) :
    |t n - firstHitTime M (δ n) n ω| ≤
      3 / M.evidence * |fluidRemainder M δ t n ω - M.evidence| := by
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  have h₁ : firstHitTime M (δ n) n ω ≤ t n + 2 := not_lt.mp h
  rw [← time_fluid_identity M hδ ht,← sub_one_mul,abs_mul,abs_of_pos hz,
    ← mul_assoc, mul_comm _ M.evidence,← mul_assoc,mul_div_cancel₀ _ hz.ne']
  exact time_near_exp (by linarith only [h₁])

include hδ hd ht

theorem timeDelayEvent_vanish :
    Tendsto (fun n => runLaw M.toSamplerData n (timeDelayEvent M δ t n)) atTop (𝓝 0) := by
  have h := crossing_lln (.gaussian M) (RefreshSchedule.gaussian_reversible M) hδ hd
    (fun n => (ht n).1) (fun n => (likelihood_gap_eq M _ _).mpr (ht n).2) two_pos
  simp only [RefreshSchedule.gaussian_stopIndex] at h
  have hv : Tendsto (fun n => (runLaw M.toSamplerData n).real (timeDelayEvent M δ t n))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => measureReal_mono ?_) h
    intro ω hω
    have he : t n + 2 < firstHitTime M (δ n) n ω := hω
    exact Or.inl ((show 2 ≤ firstHitTime M (δ n) n ω - t n by linarith).trans (le_abs_self _))
  have he := ENNReal.tendsto_ofReal hv
  rw [ENNReal.ofReal_zero] at he
  exact he.congr fun _ => ofReal_measureReal

/-- A delay larger than two time units costs at most twice the absolute
log error of the normalized remainder. No lower bound on the actual live
mean is needed. -/
theorem time_delay_bound :
    ∀ᶠ n in atTop, ∀ ω ∈ timeDelayEvent M δ t n,
      |t n - firstHitTime M (δ n) n ω| ≤
        2 * |log (normalizedRemainder M δ n ω) - log M.evidence| := by
  have ht' := centre_atTop M hδ hd (fun n => (ht n).1)
    (fun n => (likelihood_gap_eq M _ _).mpr (ht n).2)
  have hm : Tendsto (fun n => fluidLiveMean M (t n) M.likelihood) atTop (𝓝 1) :=
    (remainder_div_mass M).comp ht'
  filter_upwards [hm.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1)] with n hn
  intro ω hω
  have he : t n + 2 < firstHitTime M (δ n) n ω := hω
  have hs : stopMean M δ n ω ≤ 1 := by
    unfold stopMean
    rw [← RefreshSchedule.gaussian_liveMean]
    exact liveMean_le_one ..
  have hf : 0 < fluidLiveMean M (t n) M.likelihood := lt_trans (by norm_num) hn
  have hu : stopMean M δ n ω / fluidLiveMean M (t n) M.likelihood ≤ 2 :=
    (div_le_iff₀ hf).mpr (by linarith only [hs,hn])
  have hl := log_le_sub_one_of_pos (div_pos (stopMean_pos M δ n ω) hf)
  have hid : log (normalizedRemainder M δ n ω) - log M.evidence =
      t n - firstHitTime M (δ n) n ω + log (stopMean M δ n ω / fluidLiveMean M (t n) M.likelihood) :=
    log_weight_time M hδ ht n ω (stopMean_pos M δ n ω)
  rw [abs_of_nonpos (show t n - firstHitTime M (δ n) n ω ≤ 0 by linarith only [he])]
  linarith only [he,hl,hu,hid,neg_le_abs (log (normalizedRemainder M δ n ω) - log M.evidence)]

end ParticleReview.Shrinking
