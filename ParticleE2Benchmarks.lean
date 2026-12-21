module

public import ParticleE2Base
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # E2. Scalar checks on the rare-threshold coefficient

These evaluations take the holding curve as input. They make no
population-limit claim about either benchmark sampler. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NestedSampling
open scoped Topology
namespace ParticleReview

/-- Evaluate the E2 formula for the holding curve at the peak. -/
def holdingCoefficient (ρ : ℝ → ℝ) : ℝ :=
  let D (s : ℝ) := Real.exp (-2 * ∫ v in Ioi s, 1 - ρ v)
  D 0 + ∫ s in Ioi 0, r s * D s

theorem rareCoefficient_eq_holdingCoefficient {d : ℕ} (M : Model d) (x : Point d) :
    rareCoefficient M x = holdingCoefficient (fun s => rareHolding M s x) := rfl

/-- Pure copying contributes one at initialization and one from births. -/
theorem holdingCoefficient_copy : holdingCoefficient (fun _ => 1) = 2 := by
  simp only [holdingCoefficient,r,sub_self,integral_zero,mul_zero,Real.exp_zero,mul_one,
    integral_exp_neg_Ioi_zero]
  norm_num

/-- A single attempted prior redraw has rejection probability 1 - exp(-s).
The primitive of the birth integrand is half the decay factor. -/
theorem holdingCoefficient_priorRedraw :
    holdingCoefficient (fun s => 1 - r s) = (1 + Real.exp (-2)) / 2 := by
  let F (s : ℝ) := Real.exp (-2 * Real.exp (-s)) / 2
  let f (s : ℝ) := Real.exp (-s) * Real.exp (-2 * Real.exp (-s))
  have hd (s : ℝ) (_ : s ∈ Ici (0:ℝ)) : HasDerivAt F (f s) s := by
    have h := (((hasDerivAt_id' s).neg.exp.const_mul (-2)).exp.div_const 2)
    convert h using 1
    dsimp [f]
    ring
  have hl : Tendsto F atTop (𝓝 (1 / 2)) := by
    simpa only [mul_zero,Real.exp_zero] using
      ((Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (-2)).rexp.div_const 2)
  have hb := integral_Ioi_of_hasDerivAt_of_nonneg' hd
    (fun s _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hl
  simp only [holdingCoefficient,r,sub_sub_cancel,integral_exp_neg_Ioi]
  change Real.exp (-2 * Real.exp (-0)) + (∫ s in Ioi 0, f s) = _
  rw [hb]
  simp only [F,neg_zero,Real.exp_zero,mul_one]
  ring

end ParticleReview
