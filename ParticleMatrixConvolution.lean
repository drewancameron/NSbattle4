module

public import ParticleScaleKernel
import all ParticleScaleConvolution
import Mathlib.MeasureTheory.Group.Prod

/-! # Gaussian increments give a positive quadratic form

The difference of independent increments with half the original covariance
has the desired law. Shifting the Lebesgue variable by the first increment
then produces an integral of squares. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling NestedSampling.EvidenceBounds
namespace ParticleReview

theorem matrixNormal_difference {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (hB : B.PosDef) :
    let Q := multivariateGaussian 0 ((1 / 2 : ℝ) • B)
    MeasurePreserving (fun p : Point d × Point d => -p.1 + p.2)
      (Q.prod Q) (multivariateGaussian 0 B) := by
  intro Q
  have he : (Q.map (fun z => -z)) ∗ Q = multivariateGaussian 0 B := by
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_conv,show (fun z : Point d => -z) = (fun z => (-1 : ℝ) • z)
      by funext z; simp, charFun_map_smul,neg_one_smul]
    have hp := hB.posSemidef.smul (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    simp only [Q,charFun_multivariateGaussian hp,charFun_multivariateGaussian hB.posSemidef,
      inner_zero_right,WithLp.ofLp_neg,Matrix.mulVec_neg,neg_dotProduct,dotProduct_neg,
      Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,← Complex.exp_add]
    push_cast
    congr 1
    ring
  refine ⟨measurable_fst.neg.add measurable_snd,?_⟩
  rw [← he,Measure.conv]
  have hp := Measure.map_prod_map Q Q measurable_neg measurable_id
  rw [Measure.map_id] at hp
  rw [hp,Measure.map_map measurable_add (measurable_neg.prodMap measurable_id)]
  rfl

/-- Square identity for a jointly integrable test. Apply it separately
to each layer for which Fubini supplies the joint integrability hypothesis. -/
theorem matrixNormal_square {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (hB : B.PosDef) (h : Point d → ℝ) (hm : Measurable h)
    (hi : Integrable (fun p : Point d × Point d => h p.1 * h (p.1+p.2))
      (volume.prod (multivariateGaussian 0 B))) :
    (∫ p : Point d × Point d, h p.1 * h (p.1+p.2) ∂volume.prod (multivariateGaussian 0 B)) =
      ∫ x, (∫ z, h (x+z) ∂multivariateGaussian 0 ((1 / 2 : ℝ) • B))^2 := by
  let Q := multivariateGaussian 0 ((1 / 2 : ℝ) • B)
  let F (p : Point d × Point d) := h p.1 * h (p.1+p.2)
  let T (p : Point d × Point d × Point d) := (p.1 + p.2.1,-p.2.1 + p.2.2)
  have hT : MeasurePreserving T (volume.prod (Q.prod Q)) (volume.prod (multivariateGaussian 0 B)) :=
    ((MeasurePreserving.id volume).prod (matrixNormal_difference B hB)).comp (translate_first Q)
  have hF : Measurable F :=
    (hm.comp measurable_fst).mul (hm.comp (measurable_fst.add measurable_snd))
  have he : (∫ p, F (T p) ∂volume.prod (Q.prod Q)) =
      ∫ p, F p ∂volume.prod (multivariateGaussian 0 B) := by
    rw [← integral_map hT.measurable.aemeasurable hF.aestronglyMeasurable,hT.map_eq]
  refine he.symm.trans ?_
  rw [integral_prod (fun p => F (T p)) (hT.integrable_comp_of_integrable hi)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [F,T,add_assoc,add_neg_cancel_left]
  rw [integral_prod_mul (fun z => h (x+z)) (fun z => h (x+z)),sq]

end ParticleReview
