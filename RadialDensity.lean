module

public import RadialInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The radial prior integral and its energy derivative -/

@[expose] public section

noncomputable section
open Set Metric MeasureTheory

namespace NestedSampling.Model
variable {d : ℕ}

/-- Prior mass along one direction up to the radius of a potential level.
Integration over the sphere uses the unnormalized angular measure. -/
def radialPriorPrimitive (M : Model d) (m : Point d) (w : sphere (0 : Point d) 1) (v : ℝ) : ℝ :=
  ∫ r in 0..M.energyRadius m w v, r ^ (d - 1) * M.p (m + r • (w : Point d))

/-- Energy derivative of the radial prior primitive before angular integration. -/
def radialPriorDensity (M : Model d) (m : Point d) (w : sphere (0 : Point d) 1) (v : ℝ) : ℝ :=
  M.energyRadius m w v ^ (d - 1) * M.p (m + M.energyRadius m w v • (w : Point d)) /
    M.energySlope m w v

theorem continuous_radialPriorPrimitive (M : Model d) {m : Point d} (hm : M.V m = 0) :
    Continuous (fun z : ℝ × sphere (0 : Point d) 1 => M.radialPriorPrimitive m z.2 z.1) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (z : ℝ × sphere (0 : Point d) 1) (r : ℝ) => r ^ (d - 1) * M.p (m + r • (z.2 : Point d)))
    _ (M.continuous_energyRadius hm)
  exact (continuous_snd.pow _).mul (M.p_smooth.continuous.comp (by fun_prop))

theorem radialPriorDensity_pos (M : Model d) {m : Point d} (hm : M.V m = 0)
    (w : sphere (0 : Point d) 1) {v : ℝ} (hv : 0 < v) : 0 < M.radialPriorDensity m w v :=
  div_pos (mul_pos (pow_pos (M.energyRadius_pos hm w hv) _) (M.p_pos _)) (M.energySlope_pos hm w hv)

/-- The density integrand varies continuously in energy and direction at positive energies. -/
theorem continuousOn_radialPriorDensity (M : Model d) {m : Point d} (hm : M.V m = 0) :
    ContinuousOn (fun z : ℝ × sphere (0 : Point d) 1 => M.radialPriorDensity m z.2 z.1)
      (Ioi (0 : ℝ) ×ˢ univ) := by
  have hr := M.continuous_energyRadius hm
  have hw : Continuous (fun z : ℝ × sphere (0 : Point d) 1 => (z.2 : Point d)) :=
    continuous_subtype_val.comp continuous_snd
  exact (((hr.pow _).mul (M.p_smooth.continuous.comp (continuous_const.add (hr.smul hw)))).continuousOn).div
    (M.continuous_energySlope hm).continuousOn (fun z hz => (M.energySlope_pos hm z.2 hz.1).ne')

/-- On a fixed ray, changing the upper limit from radius to energy gives the radial
density at every positive energy. -/
theorem hasDerivAt_radialPriorPrimitive (M : Model d) {m : Point d} (hm : M.V m = 0)
    (w : sphere (0 : Point d) 1) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (M.radialPriorPrimitive m w) (M.radialPriorDensity m w v) v := by
  let g := fun r : ℝ => r ^ (d - 1) * M.p (m + r • (w : Point d))
  have hg : Continuous g := (continuous_id.pow _).mul (M.p_smooth.continuous.comp (by fun_prop))
  have hF := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 (M.energyRadius m w v))
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  change HasDerivAt (fun u => ∫ r in 0..M.energyRadius m w u, g r) _ v
  simpa [radialPriorDensity, g, div_eq_mul_inv, Function.comp_def] using
    hF.comp v (M.hasDerivAt_energyRadius hm w hv)

end NestedSampling.Model
