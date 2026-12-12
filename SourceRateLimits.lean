module

public import LocalizedChainRates
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # Limits of the two rates in localized source chaining (G4.16, G4.30) -/

@[expose] public section
noncomputable section
open Real Filter Set
open scoped Topology
namespace NestedSampling

/-- The finite-row cost in G4.16 vanishes as the actual population increases. -/
theorem tendsto_sourceRho : Tendsto sourceRho atTop (𝓝 0) := by
  let N (n : ℕ) : ℝ := n+2
  have hN : Tendsto N atTop atTop :=
    tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun n => (N n) ^ (1/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp hN
  have h1 := Tendsto.const_div_atTop (𝕜 := ℝ) hr 1
  have h2 := (isLittleO_log_rpow_atTop (r := 1/4) (by norm_num)).tendsto_div_nhds_zero.comp hN
  have he (n : ℕ) : sourceRho n = ((1+log (N n))/(N n)^(1/4:ℝ))^2 := by
    rw [div_pow, ← Real.rpow_mul_natCast (show 0 ≤ N n by dsimp [N]; positivity),
      show (1/4:ℝ)*(2:ℕ) = 1/2 by norm_num, ← Real.sqrt_eq_rpow]
    rfl
  simpa only [funext he, add_div, Function.comp_def, zero_add, zero_pow (by decide : 2 ≠ 0)]
    using (h1.add h2).pow 2

theorem sourceRho_bddAbove : BddAbove (range sourceRho) := tendsto_sourceRho.bddAbove_range

/-- The localized radius cost tends to its prescribed zero value, including
radii approaching zero through positive values. -/
theorem continuousAt_sourcePsi_zero : ContinuousAt sourcePsi 0 := by
  have hx : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) := tendsto_id
  have hlog : Tendsto (fun x : ℝ => x * log x) (𝓝 0) (𝓝 0) := by
    simpa using Real.continuous_mul_log.tendsto 0
  have hsq : Tendsto (fun x : ℝ => x*x*max (1-log x) 0) (𝓝 0) (𝓝 0) := by
    have h := (hx.mul (hx.sub hlog)).max (tendsto_const_nhds (x := (0:ℝ)) (f := 𝓝 (0:ℝ)))
    convert h using 1
    · ext x
      rw [mul_max_of_nonneg _ _ (mul_self_nonneg x), mul_zero]
      congr 1
      ring
    · simp
  have habs : Tendsto (fun x => |sourcePsi x|) (𝓝 0) (𝓝 0) := by
    convert hsq.sqrt using 1
    · ext x
      rw [show x*x*max (1-log x) 0 = (sourcePsi x)^2 by
        rw [sourcePsi, mul_pow, Real.sq_sqrt']
        ring, Real.sqrt_sq_eq_abs]
    · simp
  change Tendsto sourcePsi (𝓝 0) (𝓝 (sourcePsi 0))
  rw [show sourcePsi 0 = 0 by simp [sourcePsi]]
  exact tendsto_zero_iff_norm_tendsto_zero.mpr habs

end NestedSampling
