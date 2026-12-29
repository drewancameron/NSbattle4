module

public import ParticleTimeTrapConfinement
public import ParticleModerateHitCount
import ParticleModerateClear
import CutoffDynamics
import all ParticleTimeTrapRisk

/-! # Infinite positive moments of a fixed strict clearance count

Fix the row and the rank cut before moving the outer box. The count
search starts at zero and returns zero if the cut never clears. We use
almost sure clearance to discard exactly this null event. No evidence
stopping rule enters the count.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real NestedSampling
open scoped ENNReal
namespace ParticleReview.Shrinking
open Moderate
variable {k : ℕ} (hk : 0 < k) (n : ℕ) {b q : ℝ}

/-- On this fixed row the normalized count reaches exponentially
large thresholds with probability at least exp(−50 s³), s = j+2. -/
theorem trapFamily_clearance_tail (hb : 0 < b) :
    ∀ᶠ j in atTop, exp (-(population j)^3 * 50) ≤
      (runLaw (trapFamily hk).toSamplerData n).real {ω |
        exp ((population j)^4 / 4) ≤
          (firstStrictCount (trapFamily hk) b n ω : ℝ) / (population n)^2} := by
  let M := trapFamily hk
  have hN : 0 < population n := by unfold population; positivity
  filter_upwards [trapFamily_confinement hk,trapFamily_above_cut hk hb,eventually_ge_atTop n,
    trap_population_atTop.eventually_ge_atTop 17,
    trap_population_atTop.eventually_ge_atTop ((population n)^2)] with j hcost hcut hj hs hscale
  refine (hcost n hj).trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
  filter_upwards [gaussian_clearance_ae M hb.le n] with ω hhit
  intro hω
  have hm : trapWait (population j) ≤ firstStrictCount M b n ω := by
    by_contra! hlt
    have hhigh := hcut _ (hω _ hlt 0)
    exact (firstStrictCount_spec M n ω hhit).1.not_ge
      (hhigh.le.trans (mass_live_le_currentMass M n ω _ 0))
  have hp := exp_pos ((population j)^4 / 4)
  exact (show exp ((population j)^4 / 4) ≤ 8 * exp ((population j)^4 / 4) by
    linarith only [hp]).trans ((trapWait_large hs).trans
      (div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hm) (by positivity) hscale))

/-- The nonnegative integral records an infinite moment at every
positive real power, even though the count is finite almost surely. -/
theorem trapFamily_clearance_moment (hb : 0 < b) (hq : 0 < q) :
    (∫⁻ ω, ENNReal.ofReal (((firstStrictCount (trapFamily hk) b n ω : ℝ) /
      (population n) ^ 2) ^ q) ∂runLaw (trapFamily hk).toSamplerData n) = ⊤ := by
  let M := trapFamily hk
  let X := fun ω => (firstStrictCount M b n ω : ℝ) / (population n)^2
  have hm : Measurable X := ((measurable_of_countable (fun i : ℕ => (i : ℝ))).comp
    (measurable_firstStrictCount M b n)).div_const _
  apply top_unique
  refine le_of_tendsto (time_trap_risk_growth hq) ?_
  filter_upwards [trapFamily_clearance_tail hk n hb] with j hj
  let D := exp ((population j)^4 / 4)
  let A := {ω | D ≤ X ω}
  have hD : 0 < D := exp_pos _
  have hA : MeasurableSet A := measurableSet_le measurable_const hm
  rw [ENNReal.ofReal_mul (Real.rpow_pos_of_pos (by positivity) q).le]
  refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal hj) _).trans ?_
  rw [ofReal_measureReal,← lintegral_indicator_const hA]
  apply lintegral_mono
  intro ω
  by_cases hω : ω ∈ A
  · rw [indicator_of_mem hω]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity)
      ((div_le_self hD.le (by norm_num : (1:ℝ) ≤ 4)).trans hω) hq.le)
  rw [indicator_of_notMem hω]
  exact bot_le

/-- The strict fixed-level count on any row of the smooth ridge
family fails to have a finite positive moment of any order. -/
theorem trapFamily_clearance (hb : 0 < b) (hq : 0 < q) :
    ¬ Integrable (fun ω => ((firstStrictCount (trapFamily hk) b n ω : ℝ) /
      (population n) ^ 2) ^ q) (runLaw (trapFamily hk).toSamplerData n) := by
  intro h
  have hp := (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω =>
    Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) q)).mp h.2
  exact hp.ne (trapFamily_clearance_moment hk n hb hq)

end ParticleReview.Shrinking
