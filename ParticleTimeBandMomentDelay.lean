module

public import ParticleTimeBandMomentWindow
public import ParticleTimeModelUniform
import all ParticleTimeFreeWindow

/-! # Delays greater than two on the root-population scale

For a shrinking tolerance above one positive mesh, the second moment
on the delay event vanishes even at the full root-population scale,
independently of dimension. This uses the logarithmic error only
up to a fixed exponential in the population.

The far part uses the count tail at max(B n, y) for every y ≥ 1.
This gives a uniform cubic tail without a lower bound on B n. Together
with vanishing delay probability it suffices for the second moment.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ} {ρ : ℝ}
  (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
  (hr : 0 < ρ) (hlow : ∀ᶠ n in atTop, ρ ≤ population n * δ n)
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))

include hδ hd ht in
private theorem root_delay_tail (a : ℝ) {B : ℕ → ℝ}
    (hB : ∀ᶠ n in atTop, ∀ y : ℝ, B n ≤ y → (runLaw M.toSamplerData n).real
      {ω | y ≤ (stopIndex M.toSamplerData n ω (δ n):ℝ)} ≤ 1/y^3) :
    CubicTail (runLaw M.toSamplerData) (fun n ω =>
      |(timeDelayWindow M δ t a B n)ᶜ.indicator ((timeDelayEvent M δ t n).indicator
        (fun w => sqrt (population n) * (t n - firstHitTime M (δ n) n w))) ω|) := by
  refine (((free_log_clip M hδ a).const_mul two_pos).add (free_far_part M hB)).mono ?_
  filter_upwards [time_delay_bound M hδ hd ht] with n he
  intro ω
  have hf : 0 ≤ if B n ≤ (stopIndex M.toSamplerData n ω (δ n):ℝ)
      then (stopIndex M.toSamplerData n ω (δ n):ℝ) else 0 := by split <;> positivity
  have hl : 0 ≤ 2 * min (exp (a * population n))
      (sqrt (population n) * |log (normalizedRemainder M δ n ω) - log M.evidence|) := by positivity
  by_cases h : ω ∈ timeDelayWindow M δ t a B n
  · rw [indicator_of_notMem (notMem_compl_iff.mpr h),abs_zero]
    exact add_nonneg hl hf
  rw [indicator_of_mem (mem_compl h)]
  by_cases hd' : ω ∈ timeDelayEvent M δ t n
  · rw [indicator_of_mem hd',abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    rcases le_or_gt (sqrt (population n) * |t n - firstHitTime M (δ n) n ω|)
      (exp (a * population n)) with hu|hu
    · refine le_add_of_le_of_nonneg ?_ hf
      rw [mul_min_of_nonneg _ _ two_pos.le]
      apply le_min (hu.trans (by linarith only [exp_pos (a * population n)]))
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (he ω hd') (sqrt_nonneg _)
    · have hu' : B n < sqrt (population n) * |t n - firstHitTime M (δ n) n ω| :=
        lt_of_not_ge fun hg => h ⟨hd',hu,hg⟩
      have hk := time_delay_root_le M (ht n).1 hd'
      rw [ite_eq_left (hu'.le.trans hk)]
      exact le_add_of_nonneg_of_le hl hk
  rw [indicator_of_notMem hd',abs_zero]
  exact add_nonneg hl hf

include hδ hd hr hlow ht

/-- A root-population estimate restricted to late hits. This asserts
nothing about the root-population scale on the regular event. -/
theorem above_time_root_delay_model :
    NegligibleDelay M δ t (fun n => sqrt (population n)) := by
  obtain ⟨a,B,_,hB,hwin⟩ := above_time_root_window_model M hδ hr hlow (fun n => (ht n).1)
  let P := runLaw M.toSamplerData
  let X := fun n ω => sqrt (population n) * (t n - firstHitTime M (δ n) n ω)
  let D := timeDelayEvent M δ t
  let W := timeDelayWindow M δ t a B
  let Y := fun n => (D n).indicator (X n)
  have hD n : MeasurableSet (D n) := measurable_timeDelayEvent M δ t n
  have hY n : MemLp (Y n) 2 (P n) := by
    have hi : MemLp (firstHitTime M (δ n) n) 2 (P n) := by
      simpa [P] using firstHitTime_memLp M (hδ n) n 2
    exact (((memLp_const (t n)).sub hi).const_mul _).indicator (hD n).nullMeasurableSet
  have hWY n : (W n).indicator (Y n) = (W n).indicator (X n) := by
    funext ω
    by_cases h : ω ∈ W n
    · have h' : ω ∈ D n := h.1
      simp [Y,h,h']
    simp [h]
  have hlim : Tendsto (fun n => ∫ ω, ((W n).indicator (Y n) ω)^2 ∂P n) atTop (𝓝 0) := by
    simp_rw [hWY]
    exact hwin
  have hv : Tendsto (fun n => (P n).real (D n)) atTop (𝓝 0) := by
    simpa only [ENNReal.toReal_zero,Function.comp_def,Measure.real] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (timeDelayEvent_vanish M hδ hd ht)
  refine ⟨Eventually.of_forall hY,?_⟩
  change Tendsto (fun n => ∫ ω, (Y n ω)^2 ∂P n) atTop (𝓝 0)
  apply tendsto_order.2
  refine ⟨fun _ hb => Eventually.of_forall fun _ =>
    hb.trans_le (integral_nonneg fun _ => sq_nonneg _),?_⟩
  intro ε he
  obtain ⟨C,_,hC⟩ := time_uniform_of_window hY W (measurable_timeDelayWindow M δ t a B)
    (root_delay_tail M hδ hd ht a hB) hlim (half_pos he)
  have hv' := hv.const_mul C
  rw [mul_zero] at hv'
  filter_upwards [hv'.eventually_lt_const (half_pos he)] with n hn
  have h := (hC n _ (hD n)).trans_lt (show ε/2 + C * (P n).real (D n) < ε by linarith only [hn])
  rw [← integral_indicator (hD n)] at h
  refine lt_of_eq_of_lt (integral_congr_ae (ae_of_all _ fun ω => ?_)) h
  by_cases hω : ω ∈ D n <;> simp [Y,hω]

/-- Any smaller, possibly row-dependent deterministic scale inherits
the delay estimate. -/
theorem above_time_scaled_delay_model {s : ℕ → ℝ}
    (hs : ∀ᶠ n in atTop, 0 ≤ s n ∧ s n ≤ sqrt (population n)) :
    NegligibleDelay M δ t s := by
  let P := runLaw M.toSamplerData
  let D := timeDelayEvent M δ t
  let X := fun (c : ℝ) n => (D n).indicator (fun ω =>
    c * (t n - firstHitTime M (δ n) n ω))
  have hi c n : MemLp (X c n) 2 (P n) := by
    have hk : MemLp (firstHitTime M (δ n) n) 2 (P n) := by
      simpa [P] using firstHitTime_memLp M (hδ n) n 2
    exact (((memLp_const (t n)).sub hk).const_mul _).indicator
      (measurable_timeDelayEvent M δ t n).nullMeasurableSet
  refine ⟨Eventually.of_forall fun n => hi (s n) n,?_⟩
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
    (above_time_root_delay_model M hδ hd hr hlow ht).2
  filter_upwards [hs] with n hn
  refine integral_mono (hi _ n).integrable_sq (hi _ n).integrable_sq fun ω => ?_
  by_cases h : ω ∈ timeDelayEvent M δ t n
  · rw [indicator_of_mem h,indicator_of_mem h,sq_le_sq,abs_mul,abs_mul,abs_of_nonneg hn.1,
      abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right hn.2 (abs_nonneg _)
  simp [h]

end ParticleReview.Shrinking
