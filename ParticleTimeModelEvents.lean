module

public import ParticleTimeModelUniform
public import ParticleTimeTravelAbove

/-! # Second moments on rare events at and above the mesh -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ} {ρ p : ℝ}
  (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
  (hr : 0 < ρ) (hlow : ∀ᶠ n in atTop, ρ ≤ population n * δ n)
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
  (hp : 0 < p) (hp' : p ≤ 1/2) (hpeak : p ≤ peakExponent M)

include hδ hd hr hlow ht hp hp' hpeak

/-- Uniform integrability of the squared time errors, in event form.
This includes the critical dimension and oscillating mesh ratios. -/
theorem above_time_uniform_model {ε : ℝ} (he : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ n, ∀ E : Set (Noise M.toSamplerData n), MeasurableSet E →
      (∫ ω in E, ((population n)^p * (t n - firstHitTime M (δ n) n ω))^2
        ∂runLaw M.toSamplerData n) ≤ ε + D * (runLaw M.toSamplerData n).real E := by
  obtain ⟨B,hB⟩ := above_time_far M hr hlow
  refine time_uniform_of_window ?_ _ (measurable_timeDelayWindow M δ t 1 B)
    (time_free_window_tail M hδ hd ht hp hp' hpeak hB 1)
    (above_time_window_of_travel M hδ hr hlow (fun n => (ht n).1) (le_min hp' hpeak)
      (mesh_travel_exact M hr) B) he
  intro n
  have hi : MemLp (firstHitTime M (δ n) n) 2 (runLaw M.toSamplerData n) := by
    simpa using firstHitTime_memLp M (hδ n) n 2
  exact ((memLp_const (t n)).sub hi).const_mul _

theorem above_time_rare_model (E : ∀ n, Set (Noise M.toSamplerData n))
    (hE : ∀ n, MeasurableSet (E n))
    (hv : Tendsto (fun n => runLaw M.toSamplerData n (E n)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω in E n,
      ((population n)^p * (t n - firstHitTime M (δ n) n ω))^2 ∂runLaw M.toSamplerData n)
      atTop (𝓝 0) := by
  have hv' : Tendsto (fun n => (runLaw M.toSamplerData n).real (E n)) atTop (𝓝 0) := by
    simpa only [ENNReal.toReal_zero,Function.comp_def,Measure.real] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hv
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall fun _ => ha.trans_le (integral_nonneg fun _ => sq_nonneg _)
  intro ε he
  obtain ⟨D,_,hD⟩ := above_time_uniform_model M hδ hd hr hlow ht hp hp' hpeak (half_pos he)
  have hv'' := hv'.const_mul D
  rw [mul_zero] at hv''
  filter_upwards [hv''.eventually_lt_const (half_pos he)] with n hn
  exact (hD n _ (hE n)).trans_lt (by linarith only [hn])

/-- Delays by more than two units are negligible on every admissible
power scale. No weak convergence hypothesis enters the estimate. -/
theorem above_time_delay_model :
    NegligibleDelay M δ t (fun n => (population n)^p) := by
  constructor
  · refine Eventually.of_forall fun n => ?_
    have hi : MemLp (firstHitTime M (δ n) n) 2 (runLaw M.toSamplerData n) := by
      simpa using firstHitTime_memLp M (hδ n) n 2
    exact (((memLp_const (t n)).sub hi).const_mul _).indicator
      (measurable_timeDelayEvent M δ t n).nullMeasurableSet
  refine (above_time_rare_model M hδ hd hr hlow ht hp hp' hpeak _
    (measurable_timeDelayEvent M δ t) (timeDelayEvent_vanish M hδ hd ht)).congr ?_
  intro n
  rw [← integral_indicator (measurable_timeDelayEvent M δ t n)]
  apply integral_congr_ae
  exact ae_of_all _ fun ω => by by_cases h : ω ∈ timeDelayEvent M δ t n <;> simp [h]

end ParticleReview.Shrinking
