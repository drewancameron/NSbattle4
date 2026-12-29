module

public import ParticleTimeMomentRank

/-! # The limiting mean and variance at the population mesh

The exact fluid crossing contributes a deterministic shift. The
Gaussian evidence term contributes only to the variance, and only
in the critical dimension. Independence holds under the product
law used for the limiting projection.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking

private theorem time_projection_moments {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) (hz : (∫ y, y ∂ν) = 0)
    (c u b : ℝ) :
    let P := (μ.prod ν).map (fun z => c * (z.1 - u) + b * z.2)
    MemLp id 2 P ∧
    (∫ z, z ∂P) = c * ((∫ x, x ∂μ) - u) ∧
    variance id P = c^2 * variance id μ + b^2 * variance id ν := by
  intro P
  let f := fun x : ℝ => c * (id x - u)
  let g := fun y : ℝ => b * y
  let F := fun z : ℝ × ℝ => f z.1 + g z.2
  have hm : Measurable F := by unfold F f g; fun_prop
  have hf : MemLp f 2 μ := (hμ.sub (memLp_const _)).const_mul _
  have hg : MemLp g 2 ν := hν.const_mul _
  change MemLp id 2 ((μ.prod ν).map F) ∧
    (∫ z, id z ∂(μ.prod ν).map F) = _ ∧
    variance id ((μ.prod ν).map F) = _
  refine ⟨(memLp_map_measure_iff measurable_id.aestronglyMeasurable hm.aemeasurable).mpr
    ((hf.comp_fst ν).add (hg.comp_snd μ)),?_,?_⟩
  · rw [integral_map hm.aemeasurable measurable_id.aestronglyMeasurable]
    change (∫ z, f z.1 + g z.2 ∂μ.prod ν) = _
    rw [integral_add ((hf.comp_fst ν).integrable one_le_two)
      ((hg.comp_snd μ).integrable one_le_two),integral_fun_fst f,integral_fun_snd g,
      probReal_univ,probReal_univ,one_smul,one_smul]
    unfold f g
    rw [integral_const_mul,integral_const_mul,hz,mul_zero,add_zero,
      integral_sub (hμ.integrable one_le_two) (integrable_const u),
      integral_const,probReal_univ,one_smul]
    rfl
  · rw [variance_id_map hm.aemeasurable]
    refine (variance_add_prod hf hg).trans ?_
    unfold f g
    rw [variance_const_mul,variance_sub_const hμ.aestronglyMeasurable,variance_const_mul]
    rfl

variable {d : ℕ} (M : Model d) {ρ : ℝ}

/-- Both moments of the mesh endpoint law are finite without any
assumption on the initial log likelihood. -/
theorem meshEndpointLaw_moments (x : Point d) (hr : 0 < ρ) (hdim : 4*M.b ≤ (d:ℝ)) :
    let A := (meshRankLaw M (meshMass_pos M hr) (peakExponent_pos M) : Measure ℝ)
    let T := (meshEndpointLaw M x hr : Measure ℝ)
    MemLp id 2 T ∧
    (∫ z, z ∂T) = meshPeakCoefficient M x *
      ((∫ a, a ∂A) - (ρ * M.evidence)^(peakExponent M) / (peakExponent M + 1)) ∧
    variance id T = (meshPeakCoefficient M x)^2 * variance id A +
      if (d:ℝ) = 4*M.b then lateVariance M / M.evidence^2 else 0 := by
  intro A T
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
  have hp : peakExponent M ≤ 1 := (div_le_iff₀ hd).mpr (by linarith only [hdim,hd])
  have ha : MemLp id 2 A := meshRankLaw_memLp M hr (peakExponent_pos M) hp
  let G := gaussianReal 0 (lateVariance M).toNNReal
  have hg : MemLp id 2 G := memLp_id_gaussianReal' _ (by simp)
  have hz : (∫ y, y ∂G) = 0 := integral_id_gaussianReal
  let b := if (d:ℝ) = 4*M.b then M.evidence⁻¹ else 0
  let c := meshPeakCoefficient M x
  let u := (ρ * M.evidence)^(peakExponent M) / (peakExponent M + 1)
  have he : T = (A.prod G).map (fun z => c * (z.1 - u) + b * z.2) := by
    change (A.prod G).map (meshTimeProjection M x ρ) = _
    congr 1
    funext z
    unfold meshTimeProjection c u b
    split <;> simp [div_eq_mul_inv,mul_comm]
  rw [he]
  obtain ⟨h₁,h₂,h₃⟩ := time_projection_moments ha hg hz c u b
  refine ⟨h₁,h₂,h₃.trans ?_⟩
  have hv : variance id G = lateVariance M :=
    variance_id_gaussianReal.trans (Real.coe_toNNReal _ (lateVariance_pos M).le)
  rw [hv]
  unfold b c
  split <;> simp [div_eq_mul_inv,inv_pow,mul_comm]

end ParticleReview.Shrinking
