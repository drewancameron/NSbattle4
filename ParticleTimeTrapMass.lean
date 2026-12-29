module

public import ParticleTimeTrapModel
public import ParticleTimeTrapBox
import Mathlib.Tactic

/-! # Prior mass of the thin boxes

The box volume contains the reciprocal ridge height. The lower bound
on the density cancels this factor, leaving a cost at most quadratic
in the abscissa on the log scale.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real NestedSampling
namespace ParticleReview.Shrinking

private theorem trapBox_lower {s : ℝ} (hs : 16 ≤ s) :
    trapWidth s * trapThin s * (trapNorm * (exp (-1) * trapHeight s)) ≤
      trapModel.prior.real (trapBox s) := by
  let c := trapNorm * (exp (-1) * trapHeight s)
  have hA := measurableSet_trapBox s
  have hp : Integrable trapModel.p volume := trapDensity_integrable.const_mul trapNorm
  have hm : trapModel.prior.real (trapBox s) = ∫ x in trapBox s, trapModel.p x := by
    change (volume.withDensity (fun x => ENNReal.ofReal (trapModel.p x))).real (trapBox s) = _
    rw [withDensity_real_apply _ hA,integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun x => (trapModel.p_pos x).le)
      trapModel.p_smooth.continuous.aestronglyMeasurable]
  have hv : volume (trapBox s) ≠ ⊤ := by rw [volume_trapBox]; exact ENNReal.ofReal_ne_top
  rw [hm]
  refine le_trans ?_ (setIntegral_mono_on (f := fun _ => c)
    (integrableOn_const hv) hp.integrableOn hA (fun x hx => ?_))
  · rw [setIntegral_const,smul_eq_mul,Measure.real,volume_trapBox,
      ENNReal.toReal_ofReal (show 0 ≤ trapWidth s * trapThin s from
        mul_nonneg (exp_pos _).le (exp_pos _).le)]
  · exact mul_le_mul_of_nonneg_left (trapDensity_box hs hx).1 trapNorm_pos.le

/-- A Gaussian lower bound on the prior mass for every sufficiently
large real abscissa. -/
theorem trapBox_mass :
    ∀ᶠ s : ℝ in atTop, exp (-10*s^2) ≤ trapModel.prior.real (trapBox s) := by
  filter_upwards [eventually_ge_atTop (16:ℝ),eventually_ge_atTop (-log trapNorm)] with s hs hN
  refine le_trans ?_ (trapBox_lower hs)
  rw [trapWidth,trapThin,trapHeight,← exp_log trapNorm_pos,← exp_add,← exp_add,← exp_add,
    ← exp_add,exp_le_exp]
  nlinarith only [hs,hN,sq_nonneg (s-1)]

end ParticleReview.Shrinking
