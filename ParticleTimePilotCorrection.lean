module

public import ParticleTimePilotLimit
import Mathlib.Analysis.Calculus.DSlope
import StoppingMeasurability

/-! # Replacing the fluid log mean by the fitted pilot term

The scaled log of the fluid mean has a negative limit. Adding the
positive pilot term cancels that limit at the peak scale. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Real Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ} {x : Point d} {ρ : ℝ}

/-- Add this correction to the observed log mean at the target hit. -/
def timePilotCorrection (δ : ℕ → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  let k := stopIndex M.toSamplerData n ω (δ n)
  timePilot M δ n ω * (remainingWeight n k)^(peakExponent M) / (1 + peakExponent M)

theorem measurable_timePilotCorrection (δ : ℕ → ℝ) (n : ℕ) :
    Measurable (timePilotCorrection M δ n) := by
  have hk := measurable_stopIndex M.toSamplerData n (δ n)
  exact ((measurable_timePilot M δ n).mul ((measurable_of_countable
    (fun k => (remainingWeight n k) ^ (peakExponent M))).comp hk)).div_const _

variable (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))

include hδ hr hρ ht

/-- First-order logarithm at the exact fluid crossing. -/
theorem timePilot_fluid_log (hx : M.V x = 0) :
    Tendsto (fun n => (population n)^(peakExponent M) * log (fluidLiveMean M (t n) M.likelihood))
      atTop (𝓝 (-(meshPeakCoefficient M x * (ρ * M.evidence)^(peakExponent M) /
        (1 + peakExponent M)))) := by
  let m := fun n => fluidLiveMean M (t n) M.likelihood
  have hf := mesh_peak_fluid M (peakExponent_pos M) (meshPeak_ellipsoid M hx) hδ hr hρ ht
  rw [add_comm (peakExponent M) 1] at hf
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hm : Tendsto m atTop (𝓝 1) := by
    have h := (hf.div_atTop ((tendsto_rpow_atTop (peakExponent_pos M)).comp hN)).const_sub 1
    rw [sub_zero] at h
    refine h.congr fun n => ?_
    have hp : 0 < population n := by unfold population; positivity
    rw [Function.comp_apply, mul_div_cancel_left₀ _ (rpow_pos_of_pos hp _).ne',sub_sub_cancel]
  have hs : Tendsto (fun n => dslope log 1 (m n)) atTop (𝓝 1) := by
    have hc : ContinuousAt (dslope log 1) 1 :=
      continuousAt_dslope_same.mpr (Real.differentiableAt_log one_ne_zero)
    have h := hc.tendsto.comp hm
    rwa [dslope_same,Real.deriv_log,inv_one] at h
  have h := hf.neg.mul hs
  rw [mul_one] at h
  refine h.congr fun n => ?_
  have hd := sub_smul_dslope log 1 (m n)
  rw [smul_eq_mul, log_one, sub_zero] at hd
  unfold m at hd ⊢
  rw [← hd]
  ring

/-- Error from estimating the unknown fluid log term, on its natural
scale in every dimension and at any positive limiting mesh ratio. -/
theorem timePilot_correction :
    Tendsto (fun z => (population z.1)^(peakExponent M) *
      (log (fluidLiveMean M (t z.1) M.likelihood) + timePilotCorrection M δ z.1 z.2))
      (probabilityRows M) (𝓝 0) := by
  obtain ⟨x,hx⟩ := M.minimum_zero
  have hc := timePilot_limit M hx hδ (mesh_tolerance_zero hρ)
  have hw := (timePilot_mesh_mass M hδ hρ).rpow_const (Or.inr (peakExponent_pos M).le)
  have hf := (timePilot_fluid_log M hδ hr hρ ht hx).comp (probabilityRows_atTop M)
  have h := hf.add ((hc.mul hw).div_const (1 + peakExponent M))
  rw [neg_add_cancel] at h
  refine h.congr fun z => ?_
  have hn : 0 < population z.1 := by unfold population; positivity
  simp only [Function.comp_apply, timePilotCorrection]
  rw [Real.mul_rpow hn.le (show 0 ≤ remainingWeight z.1
    (stopIndex M.toSamplerData z.1 z.2 (δ z.1)) from (exp_pos _).le)]
  ring

end ParticleReview.Shrinking
