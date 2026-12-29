module

public import ParticleMeshFlowAnalysisBase
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Derivatives of the terminal transform and accumulated immigration -/

@[expose] public section
noncomputable section
open MeasureTheory Real Filter NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) (x : Point d) {t : ℝ}

theorem meshHolding_continuous : Continuous (fun s => rareHolding M s x) := by
  have hp : Continuous (fun v : ℝ => (v, x)) := continuous_id.prodMk continuous_const
  simpa only [Function.comp_def,Function.uncurry_apply_pair] using (continuous_rareHolding M).comp hp

theorem meshLog_deriv (J : ℕ) (ht : 0 ≤ t) (s : ℝ) :
    HasDerivAt (meshLog M x J t)
      (-(1 - exp (-meshLog M x J t s)) * rareHolding M s x) s := by
  let y := exp (t * exp (-(J:ℝ))) - 1
  let U := fun z => ∫ v in z..(J:ℝ), rareHolding M v x
  have hy : 0 ≤ y := sub_nonneg.mpr (one_le_exp_iff.mpr (mul_nonneg ht (exp_pos _).le))
  have hu : 0 < 1 + y * exp (U s) := by positivity
  have h := meshHolding_continuous M x
  have hd : HasDerivAt U (-rareHolding M s x) s :=
    intervalIntegral.integral_hasDerivAt_left (h.intervalIntegrable s J)
      h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
  have he := ((hd.exp.const_mul y).const_add 1).log hu.ne'
  change HasDerivAt (fun z => log (1 + y * exp (U z)))
    (-(1 - exp (-log (1+y*exp (U s)))) * rareHolding M s x) s
  rw [exp_neg,exp_log hu]
  convert he using 1
  field_simp
  ring

theorem meshLog_continuous (J : ℕ) (ht : 0 ≤ t) : Continuous (meshLog M x J t) :=
  continuous_iff_continuousAt.mpr fun s => (meshLog_deriv M x J ht s).continuousAt

theorem meshImm_deriv (a : ℝ) (J : ℕ) (ht : 0 ≤ t) (s : ℝ) :
    HasDerivAt (meshImm M x a J t)
      (-(a * exp s * (1 - rareHolding M s x) * (1 - exp (-meshLog M x J t s)))) s := by
  have h : Continuous (fun z => a * exp z * (1 - rareHolding M z x) *
      (1 - exp (-meshLog M x J t z))) :=
    ((continuous_const.mul continuous_exp).mul (continuous_const.sub (meshHolding_continuous M x))).mul
      (continuous_const.sub (continuous_exp.comp (meshLog_continuous M x J ht).neg))
  exact intervalIntegral.integral_hasDerivAt_left (h.intervalIntegrable s J)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem meshCost_deriv (a : ℝ) (J : ℕ) (ht : 0 ≤ t) (s c : ℝ) :
    HasDerivAt (fun z => meshCost M x a J t z c)
      (-((1 - exp (-meshLog M x J t s)) *
        (rareHolding M s x * c + a * exp s * (1 - rareHolding M s x)))) s := by
  convert (meshImm_deriv M x a J ht s).add ((meshLog_deriv M x J ht s).const_mul c) using 1
  · rfl
  · ring

end ParticleReview.Shrinking
