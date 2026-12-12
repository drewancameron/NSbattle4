module

public import Challenge

/-! # Reflection symmetry of the centred Gaussian proposal -/

@[expose] public section

open MeasureTheory ProbabilityTheory
namespace NestedSampling.SamplerData
variable {d : ℕ}

/-- The proposal increment has the same law on reversing its direction. -/
theorem measurePreserving_neg_proposal (M : SamplerData d) :
    MeasurePreserving (fun e : Point d => -e) M.proposal M.proposal := by
  refine ⟨measurable_neg, Measure.ext_of_charFun ?_⟩
  funext t
  rw [show (fun e : Point d => -e) = (fun e => (-1 : ℝ) • e) by funext e; simp,
    charFun_map_smul, neg_one_smul]
  change charFun (multivariateGaussian 0 M.S) (-t) = charFun (multivariateGaussian 0 M.S) t
  rw [charFun_multivariateGaussian M.S_pos.posSemidef, charFun_multivariateGaussian M.S_pos.posSemidef]
  simp [Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg]
end NestedSampling.SamplerData
