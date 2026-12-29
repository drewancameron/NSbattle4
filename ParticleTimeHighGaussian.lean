module

public import ParticleTimeClosureDefs
import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Independent Gaussian contributions above the mesh

Scaling the rank limit by the peak coefficient and adding independent
evidence noise gives exactly the variance in the above-mesh time law.
Only the critical exponent retains evidence noise in the limit. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking.TimeClosure

private theorem high_gaussian_sum {K : ℝ} (hK : 0 ≤ K) (c d : ℝ) :
    ((gaussianReal 0 K.toNNReal).prod (gaussianReal 0 1)).map
      (fun z => c * z.1 + 0 + d * z.2) =
      gaussianReal 0 (c^2 * K + d^2).toNNReal := by
  let P := gaussianReal 0 K.toNNReal
  let Q := gaussianReal 0 1
  have h : (P.prod Q).map (fun z => c * z.1 + 0 + d * z.2) =
      (P.map (c * ·)) ∗ (Q.map (d * ·)) := by
    rw [Measure.conv,Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    simp only [add_zero,Function.comp_def,Prod.map_fst,Prod.map_snd]
  rw [h]
  unfold P Q
  rw [gaussianReal_map_const_mul,gaussianReal_map_const_mul,gaussianReal_conv_gaussianReal,
    mul_zero,mul_zero,add_zero,mul_one]
  congr 1
  rw [← NNReal.coe_inj]
  simp only [NNReal.coe_add,NNReal.coe_mul,NNReal.coe_mk,Real.coe_toNNReal K hK,
    Real.coe_toNNReal _ (add_nonneg (mul_nonneg (sq_nonneg c) hK) (sq_nonneg d))]

/-- The Gaussian affine image used by the fitted law coincides with the
above-mesh sampling limit, including a possibly zero second coefficient. -/
theorem high_gaussian {d : ℕ} (M : Model d) (x : Point d) :
    let p := peakExponent M
    let c := meshPeakCoefficient M x
    let D := (if p = 1/2 then (1:ℝ) else 0) * Real.sqrt (lateVariance M / M.evidence^2)
    let Q := gaussianReal 0 (rareCoefficient M x * timeBandStepConstant p).toNNReal
    let V := rareCoefficient M x * (c^2 * timeBandStepConstant p) +
      (if p = 1/2 then 1/M.evidence else 0)^2 * lateVariance M
    (Q.prod (gaussianReal 0 1)).map (fun z => c * z.1 + 0 + D * z.2) =
      gaussianReal 0 V.toNNReal := by
  intro p c D Q V
  have hp : 0 < p := peakExponent_pos M
  have ht : 0 < timeBandStepConstant p := by unfold timeBandStepConstant; positivity
  have hK := (mul_pos (rareCoefficient_mem_Ioo M x).1 ht).le
  have hV : c^2 * (rareCoefficient M x * timeBandStepConstant p) + D^2 = V := by
    unfold D V
    rw [mul_pow (if p = 1/2 then (1:ℝ) else 0),
      Real.sq_sqrt (div_nonneg (lateVariance_pos M).le (sq_nonneg M.evidence))]
    split <;> ring
  exact (high_gaussian_sum hK c D).trans (by rw [hV])

end ParticleReview.Shrinking.TimeClosure
