module

public import EvidenceProposalDensity
import all ParticleLateRareMinor

/-! # Lower bound on the original Gaussian proposal over a ball -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real NestedSampling
open scoped MatrixOrder Matrix.Norms.L2Operator
namespace ParticleReview.Shrinking
variable {d : ℕ}

private theorem motion_density (D : SamplerData d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ R : ℝ, ∀ g : Point d, ‖g‖ ≤ R →
      c * exp (-(C * R^2)) ≤ D.proposalDensity g := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) ((CFC.sqrt D.S)⁻¹)
  have h (g : Point d) : D.proposalDensity g = D.proposalDensity 0 * exp (-‖L g‖^2/2) := by
    simp only [SamplerData.proposalDensity,gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,
      Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      ← exp_sum,← Finset.sum_div,Finset.sum_neg_distrib,EuclideanSpace.norm_sq_eq,
      Real.norm_eq_abs,sq_abs,map_zero,PiLp.zero_apply,zero_pow (by decide : 2 ≠ 0),
      neg_zero,zero_div,exp_zero,mul_one,L,mul_assoc]
  refine ⟨_,1+‖L‖^2,density_pos D 0,by positivity,fun R g hg => ?_⟩
  rw [h g]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (density_pos D _).le
  have hs := (L.le_opNorm g).trans (mul_le_mul_of_nonneg_left hg (norm_nonneg L))
  have ht := pow_le_pow_left₀ (norm_nonneg _) hs 2
  rw [mul_pow] at ht
  linarith only [ht,sq_nonneg R,sq_nonneg ‖L g‖]

/-- Uniform lower density bound tested against any nonnegative
integrable function supported in a ball of radius R about the seed. -/
theorem time_motion_lower (M : Model d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (r : Point d) (R : ℝ), 0 ≤ R →
    ∀ f : Point d → ℝ, Measurable f → (∀ y, 0 ≤ f y) → Integrable f volume →
    (∀ y, R < ‖y-r‖ → f y = 0) →
    c * exp (-(C * R^2)) * (∫ y, f y) ≤ ∫ g, f (r+g) ∂M.proposal := by
  let D := M.toSamplerData
  obtain ⟨c,C,hc,hC,h⟩ := motion_density D
  refine ⟨c,C,hc,hC,fun r R _ f hf hp hi hs => ?_⟩
  have hm : Measurable (fun g => f (r+g)) := hf.comp (measurable_const_add r)
  have ht : Integrable (fun g => f (r+g)) volume :=
    (measurePreserving_add_left volume r).integrable_comp_of_integrable hi
  have hj : Integrable (fun g => D.proposalDensity g * f (r+g)) volume :=
    ht.bdd_mul D.measurable_proposalDensity.aestronglyMeasurable
      (ae_of_all _ fun g => by
        rw [Real.norm_eq_abs,abs_of_nonneg (D.proposalDensity_nonneg _)]
        exact D.proposalDensity_le g)
  have hl : M.proposal = _ := D.proposal_eq_withDensity
  rw [hl,integral_withDensity_eq_integral_toReal_smul D.measurable_proposalDensity.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (D.proposalDensity_nonneg _),smul_eq_mul]
  rw [← integral_add_left_eq_self f r,← integral_const_mul]
  refine integral_mono (ht.const_mul _) hj fun g => ?_
  by_cases hg : ‖g‖ ≤ R
  · exact mul_le_mul_of_nonneg_right (h R g hg) (hp _)
  simp only [hs (r+g) (by rw [add_sub_cancel_left]; exact lt_of_not_ge hg),mul_zero,le_refl]

end ParticleReview.Shrinking
