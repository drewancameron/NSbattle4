module

public import ParticleMeshExponent
public import ParticleE2Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # First two derivatives of the proposed mesh exponent at zero

Both identities are deterministic. They differentiate `exp s * meshScale ^ m`
in time for `m = 1, 2` and integrate over the half line. No derivative in
the Laplace parameter is taken here, and nothing is asserted about the law
of a rescaled rank total. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NestedSampling
open scoped Topology
namespace ParticleReview.Shrinking

section Curve
variable {ρ : ℝ → ℝ}

/-- Minus the tail integral of the loss, written as a global primitive. -/
private def meshPrim (ρ : ℝ → ℝ) (s : ℝ) : ℝ :=
  (∫ v in (0:ℝ)..s, 1 - ρ v) - ∫ v in Ioi (0:ℝ), 1 - ρ v

private def meshSquare (ρ : ℝ → ℝ) (s : ℝ) : ℝ := Real.exp (2 * meshPrim ρ s - s)

private theorem meshPrim_deriv (hc : Continuous ρ) (s : ℝ) :
    HasDerivAt (meshPrim ρ) (1 - ρ s) s := by
  have hf : Continuous (fun v => 1 - ρ v) := continuous_const.sub hc
  exact (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 s)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).sub_const _

private theorem meshPrim_eq (hi : IntegrableOn (fun v => 1 - ρ v) (Ioi 0)) {s : ℝ}
    (hs : 0 ≤ s) : meshPrim ρ s = -∫ v in Ioi s, 1 - ρ v := by
  have h := intervalIntegral.integral_interval_add_Ioi hi (hi.mono_set (Ioi_subset_Ioi hs))
  unfold meshPrim
  linarith

private theorem meshPrim_tendsto (hi : IntegrableOn (fun v => 1 - ρ v) (Ioi 0)) :
    Tendsto (meshPrim ρ) atTop (𝓝 0) := by
  have h := (intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id).sub_const
    (∫ v in Ioi (0:ℝ), 1 - ρ v)
  rw [sub_self] at h
  exact h

private theorem meshPrim_nonpos (h1 : ∀ v, ρ v ≤ 1)
    (hi : IntegrableOn (fun v => 1 - ρ v) (Ioi 0)) {s : ℝ} (hs : 0 ≤ s) :
    meshPrim ρ s ≤ 0 := by
  rw [meshPrim_eq hi hs]
  exact neg_nonpos.mpr (integral_nonneg fun v => sub_nonneg.mpr (h1 v))

private theorem exp_cancel (s J : ℝ) : Real.exp s * Real.exp (-s - J) = Real.exp (-J) := by
  rw [← Real.exp_add]
  congr 1
  ring

private theorem exp_cancel_sq (s J : ℝ) :
    Real.exp s * Real.exp (-s - J) ^ 2 = Real.exp (-s) * Real.exp (-2 * J) := by
  rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- The time derivative of `exp s * c s` integrates to one minus `c 0`. -/
theorem meshScale_mean_of (hc : Continuous ρ) (h1 : ∀ v, ρ v ≤ 1)
    (hi : IntegrableOn (fun v => 1 - ρ v) (Ioi 0)) :
    Real.exp (-(0:ℝ) - ∫ v in Ioi (0:ℝ), 1 - ρ v) +
      ∫ s in Ioi (0:ℝ), Real.exp s * (1 - ρ s) *
        Real.exp (-s - ∫ v in Ioi s, 1 - ρ v) = 1 := by
  have hd : ∀ s ∈ Ici (0:ℝ), HasDerivAt (fun s => Real.exp (meshPrim ρ s))
      (Real.exp (meshPrim ρ s) * (1 - ρ s)) s := fun s _ => (meshPrim_deriv hc s).exp
  have hl : Tendsto (fun s => Real.exp (meshPrim ρ s)) atTop (𝓝 1) := by
    have h := (Real.continuous_exp.tendsto 0).comp (meshPrim_tendsto hi)
    rw [Real.exp_zero] at h
    exact h
  have hb : (∫ s in Ioi (0:ℝ), Real.exp (meshPrim ρ s) * (1 - ρ s)) =
      1 - Real.exp (meshPrim ρ 0) :=
    integral_Ioi_of_hasDerivAt_of_nonneg' hd
      (fun s _ => mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (h1 s))) hl
  have he : ∀ s ∈ Ioi (0:ℝ), Real.exp s * (1 - ρ s) *
      Real.exp (-s - ∫ v in Ioi s, 1 - ρ v) = Real.exp (meshPrim ρ s) * (1 - ρ s) := by
    intro s hs
    calc Real.exp s * (1 - ρ s) * Real.exp (-s - ∫ v in Ioi s, 1 - ρ v)
        = (Real.exp s * Real.exp (-s - ∫ v in Ioi s, 1 - ρ v)) * (1 - ρ s) := by ring
      _ = Real.exp (meshPrim ρ s) * (1 - ρ s) := by
        rw [exp_cancel, meshPrim_eq hi (le_of_lt hs)]
  rw [setIntegral_congr_fun measurableSet_Ioi he, hb, meshPrim_eq hi le_rfl, neg_zero, zero_sub]
  ring

/-- The time derivative of `exp s * c s ^ 2` gives the second cumulant. -/
theorem meshScale_second_of (hc : Continuous ρ) (h0 : ∀ v, 0 ≤ ρ v) (h1 : ∀ v, ρ v ≤ 1)
    (hi : IntegrableOn (fun v => 1 - ρ v) (Ioi 0)) :
    2 * (Real.exp (-(0:ℝ) - ∫ v in Ioi (0:ℝ), 1 - ρ v) ^ 2 +
      ∫ s in Ioi (0:ℝ), Real.exp s * (1 - ρ s) *
        Real.exp (-s - ∫ v in Ioi s, 1 - ρ v) ^ 2) =
    Real.exp (-2 * ∫ v in Ioi (0:ℝ), 1 - ρ v) +
      ∫ s in Ioi (0:ℝ), Real.exp (-s) * Real.exp (-2 * ∫ v in Ioi s, 1 - ρ v) := by
  have hd : ∀ s : ℝ, HasDerivAt (meshSquare ρ)
      (meshSquare ρ s * (2 * (1 - ρ s) - 1)) s := fun s =>
    (((meshPrim_deriv hc s).const_mul 2).sub (hasDerivAt_id' s)).exp
  have hcP : Continuous (meshPrim ρ) :=
    continuous_iff_continuousAt.mpr fun s => (meshPrim_deriv hc s).continuousAt
  have hcB : Continuous (meshSquare ρ) :=
    Real.continuous_exp.comp ((continuous_const.mul hcP).sub continuous_id)
  have hBle : ∀ s : ℝ, 0 ≤ s → meshSquare ρ s ≤ Real.exp (-s) := by
    intro s hs
    exact Real.exp_le_exp.mpr (by linarith [meshPrim_nonpos h1 hi hs])
  have hBi : IntegrableOn (meshSquare ρ) (Ioi 0) := by
    refine Integrable.mono' (integrableOn_exp_neg_Ioi 0) hcB.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_eq_abs, meshSquare, abs_of_pos (Real.exp_pos _)]
    exact hBle s (le_of_lt hs)
  have hB'i : IntegrableOn (fun s => meshSquare ρ s * (2 * (1 - ρ s) - 1)) (Ioi 0) := by
    refine Integrable.mono' (integrableOn_exp_neg_Ioi 0)
      (hcB.mul ((continuous_const.mul (continuous_const.sub hc)).sub
        continuous_const)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hp : 0 < meshSquare ρ s := Real.exp_pos _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp]
    calc meshSquare ρ s * |2 * (1 - ρ s) - 1| ≤ meshSquare ρ s * 1 :=
          mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [h1 s], by linarith [h0 s]⟩) hp.le
      _ ≤ Real.exp (-s) := by rw [mul_one]; exact hBle s (le_of_lt hs)
  have hl : Tendsto (meshSquare ρ) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun s => (Real.exp_pos _).le)
      (by filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs using hBle s hs)
      Real.tendsto_exp_neg_atTop_nhds_zero
  have hb : (∫ s in Ioi (0:ℝ), meshSquare ρ s * (2 * (1 - ρ s) - 1)) =
      0 - meshSquare ρ 0 :=
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun s _ => hd s) hB'i hl
  have hBs : ∀ s : ℝ, 0 ≤ s → meshSquare ρ s =
      Real.exp (-s) * Real.exp (-2 * ∫ v in Ioi s, 1 - ρ v) := by
    intro s hs
    rw [meshSquare, meshPrim_eq hi hs, ← Real.exp_add]
    congr 1
    ring
  have he : ∀ s ∈ Ioi (0:ℝ), Real.exp s * (1 - ρ s) *
      Real.exp (-s - ∫ v in Ioi s, 1 - ρ v) ^ 2 =
      (meshSquare ρ s * (2 * (1 - ρ s) - 1) + meshSquare ρ s) / 2 := by
    intro s hs
    calc Real.exp s * (1 - ρ s) * Real.exp (-s - ∫ v in Ioi s, 1 - ρ v) ^ 2
        = (Real.exp s * Real.exp (-s - ∫ v in Ioi s, 1 - ρ v) ^ 2) * (1 - ρ s) := by ring
      _ = meshSquare ρ s * (1 - ρ s) := by rw [exp_cancel_sq, hBs s (le_of_lt hs)]
      _ = _ := by ring
  have hsum : (∫ s in Ioi (0:ℝ),
      (meshSquare ρ s * (2 * (1 - ρ s) - 1) + meshSquare ρ s) / 2) =
      ((0 - meshSquare ρ 0) + ∫ s in Ioi (0:ℝ), meshSquare ρ s) / 2 := by
    rw [integral_div, integral_add hB'i hBi, hb]
  have h0' : Real.exp (-(0:ℝ) - ∫ v in Ioi (0:ℝ), 1 - ρ v) ^ 2 =
      Real.exp (-2 * ∫ v in Ioi (0:ℝ), 1 - ρ v) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hB0 : meshSquare ρ 0 = Real.exp (-2 * ∫ v in Ioi (0:ℝ), 1 - ρ v) := by
    rw [hBs 0 le_rfl, neg_zero, Real.exp_zero, one_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi he, hsum, h0', hB0,
    setIntegral_congr_fun measurableSet_Ioi (fun s hs => hBs s (le_of_lt hs))]
  ring

end Curve

variable {d : ℕ} (M : Model d) (x : Point d)

theorem meshScale_holding_continuous : Continuous (fun v => rareHolding M v x) := by
  have hpair : Continuous (fun v : ℝ => (v,x)) := continuous_id.prodMk continuous_const
  simpa only [Function.comp_def,Function.uncurry_apply_pair] using
    (continuous_rareHolding M).comp hpair

theorem meshScale_loss_integrable :
    IntegrableOn (fun v => 1 - rareHolding M v x) (Ioi 0) :=
  integrableOn_rareLoss M (rareHolding_tail M) x (le_refl 0)

/-- The linear coefficient in the expansion of the exponent is one. -/
theorem meshScale_mean :
    meshScale M x 0 + ∫ s in Ioi 0, Real.exp s * (1 - rareHolding M s x) * meshScale M x s
      = 1 :=
  meshScale_mean_of (meshScale_holding_continuous M x)
    (fun v => (rareHolding_mem_Icc M v x).2) (meshScale_loss_integrable M x)

/-- The quadratic term has coefficient minus half the E2 coefficient. -/
theorem meshScale_second :
    2 * ((meshScale M x 0) ^ 2 +
      ∫ s in Ioi 0, Real.exp s * (1 - rareHolding M s x) * (meshScale M x s) ^ 2)
      = rareCoefficient M x :=
  meshScale_second_of (meshScale_holding_continuous M x)
    (fun v => (rareHolding_mem_Icc M v x).1) (fun v => (rareHolding_mem_Icc M v x).2)
    (meshScale_loss_integrable M x)

end ParticleReview.Shrinking
