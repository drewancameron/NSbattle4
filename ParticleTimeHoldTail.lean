module

public import ParticleTimeHoldLaw
public import ParticleTimeHoldLog
public import ParticleTimeMomentBound

/-! # Two estimates for late stopping times

Up to a deterministic threshold, control the logarithm of the normalized remainder.
Beyond it use the geometric bound on the event index directly. Only
the delay is estimated this way. No logarithmic moment of a completed
total or of the normalized remainder is asserted.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Real Set Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t a : ℕ → ℝ}

/-- A stretched exponential in the square root of the log threshold. -/
def PriorLogSqrtTail : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∀ᶠ u : ℝ in atTop,
    M.prior.real {x | exp (u^2) ≤ |log (M.likelihood x)|} ≤ exp (-b*u)

variable (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))

include hδ hd ht in
theorem time_delay_tail_of_split (R : ℕ → ℝ) {C : ℝ} (hC : 0 < C)
    (h : ∀ᶠ n in atTop, ∀ y : ℝ, 1 ≤ y → y ≤ R n →
      (runLaw M.toSamplerData n).real {ω | y ≤ sqrt (population n) *
        |log (normalizedRemainder M δ n ω) - log M.evidence|} ≤ C/y^3)
    (hfar : ∀ᶠ n in atTop, ∀ y : ℝ, R n ≤ y →
      (runLaw M.toSamplerData n).real {ω | y ≤ (stopIndex M.toSamplerData n ω (δ n):ℝ)}
        ≤ 1/y^3) :
    CubicTail (runLaw M.toSamplerData) (fun n ω =>
      |(timeDelayEvent M δ t n).indicator (fun w =>
        sqrt (population n) * (t n - firstHitTime M (δ n) n w)) ω|) := by
  refine ⟨(C+1)*2^3,by positivity,?_⟩
  filter_upwards [h,hfar,time_delay_bound M hδ hd ht]
    with n hn hf he
  intro y hy
  have hy' := zero_lt_one.trans_le hy
  by_cases hsmall : y < 2
  · exact measureReal_le_one.trans ((one_le_div (by positivity)).mpr
      ((pow_le_pow_left₀ hy'.le hsmall.le 3).trans (le_mul_of_one_le_left (by positivity)
        (le_add_of_nonneg_left hC.le))))
  have ha (ω) (hw : y ≤ |(timeDelayEvent M δ t n).indicator (fun w =>
        sqrt (population n) * (t n - firstHitTime M (δ n) n w)) ω|) :
      ω ∈ timeDelayEvent M δ t n ∧
      y ≤ sqrt (population n) * |t n - firstHitTime M (δ n) n ω| := by
    by_cases hω : ω ∈ timeDelayEvent M δ t n
    · rw [indicator_of_mem hω,abs_mul,abs_of_nonneg (sqrt_nonneg _)] at hw
      exact ⟨hω,hw⟩
    rw [indicator_of_notMem hω,abs_zero] at hw
    exact (hy'.not_ge hw).elim
  rcases le_total y (R n) with hu|hu
  · refine (measureReal_mono ?_).trans ((hn (y/2) (by linarith)
      ((half_le_self hy'.le).trans hu)).trans ?_)
    · intro ω hω
      obtain ⟨hω',hle⟩ := ha ω hω
      have hl := hle.trans (mul_le_mul_of_nonneg_left (he ω hω') (sqrt_nonneg _))
      change y/2 ≤ sqrt (population n) * |log (normalizedRemainder M δ n ω) - log M.evidence|
      linarith only [hl]
    rw [div_pow,div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
      (by positivity)
  · refine (measureReal_mono ?_).trans ((hf y hu).trans
      (div_le_div_of_nonneg_right (by linarith) (by positivity)))
    intro ω hω
    obtain ⟨hω',hle⟩ := ha ω hω
    change t n + 2 < firstHitTime M (δ n) n ω at hω'
    rw [abs_of_nonpos (by linarith : t n - firstHitTime M (δ n) n ω ≤ 0)] at hle
    have hN : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hw : sqrt (population n) ≤ population n := by
      rw [sqrt_le_iff]
      exact ⟨zero_le_one.trans hN,le_self_pow₀ hN (by decide)⟩
    apply hle.trans
    refine (mul_le_mul hw (by linarith [(ht n).1] :
      -(t n - firstHitTime M (δ n) n ω) ≤ firstHitTime M (δ n) n ω)
      (by linarith) (by linarith)).trans_eq ?_
    exact mul_div_cancel₀ _ (by linarith : population n ≠ 0)

include hδ ht in
theorem time_tail_of_delay
    (hdelay : CubicTail (runLaw M.toSamplerData) (fun n ω =>
      |(timeDelayEvent M δ t n).indicator (fun w =>
        sqrt (population n) * (t n - firstHitTime M (δ n) n w)) ω|))
    (ha : ∀ᶠ n in atTop, 0 ≤ a n ∧ a n ≤ sqrt (population n))
    (hg : CubicTail (runLaw M.toSamplerData) (fun n ω => a n *
      |normalizedRemainder M δ n ω - fluidRemainder M δ t n ω|)) :
    CubicTail (runLaw M.toSamplerData)
      (fun n ω => |a n * (t n - firstHitTime M (δ n) n ω)|) := by
  refine ((time_regular_tail M hδ ht ha hg).add hdelay).mono ?_
  filter_upwards [ha] with n hn ω
  by_cases h : ω ∈ timeDelayEvent M δ t n
  · rw [indicator_of_mem h,abs_mul,abs_of_nonneg hn.1]
    refine le_add_of_nonneg_of_le (abs_nonneg _) ?_
    rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right hn.2 (abs_nonneg _)
  rw [indicator_of_mem (mem_compl h)]
  exact le_add_of_nonneg_right (abs_nonneg _)

variable (hscale : ∀ᶠ n in atTop, log ((1+δ n)/δ n) ≤ sqrt (population n) / 2)
  (hlog : PriorLogSqrtTail M)

include hδ hd ht hscale hlog

theorem time_hold_delay_tail :
    CubicTail (runLaw M.toSamplerData) (fun n ω =>
      |(timeDelayEvent M δ t n).indicator (fun w =>
        sqrt (population n) * (t n - firstHitTime M (δ n) n w)) ω|) := by
  obtain ⟨c,C,hc,hC,h⟩ := time_hold_log M hδ hlog
  exact time_delay_tail_of_split M hδ hd ht (fun n => exp (c*population n^2))
    hC h (firstHitTime_far M hδ hscale hc)

theorem time_hold_tail
    (ha : ∀ᶠ n in atTop, 0 ≤ a n ∧ a n ≤ sqrt (population n))
    (hg : CubicTail (runLaw M.toSamplerData) (fun n ω => a n *
      |normalizedRemainder M δ n ω - fluidRemainder M δ t n ω|)) :
    CubicTail (runLaw M.toSamplerData)
      (fun n ω => |a n * (t n - firstHitTime M (δ n) n ω)|) :=
  time_tail_of_delay M hδ ht (time_hold_delay_tail M hδ hd ht hscale hlog) ha hg

end ParticleReview.Shrinking
