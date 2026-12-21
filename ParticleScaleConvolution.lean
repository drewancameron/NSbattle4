module

public import ParticleScaleKernel
import Mathlib.MeasureTheory.Group.Prod

/-! # Gaussian increments give a positive quadratic form

The difference of independent increments with half the original variance
has the desired law. Shifting the Lebesgue variable by the first increment
then produces an integral of squares. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling NestedSampling.EvidenceBounds
namespace ParticleReview

theorem scaleNormal_difference (d : ℕ) (σ s : ℝ) :
    let Q := scaleNormal d (σ / Real.sqrt 2) s
    MeasurePreserving (fun p : Point d × Point d => -p.1 + p.2)
      (Q.prod Q) (scaleNormal d σ s) := by
  intro Q
  have he : (Q.map (fun z => -z)) ∗ Q = scaleNormal d σ s := by
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_conv,show (fun z : Point d => -z) = (fun z => (-1 : ℝ) • z)
      by funext z; simp, charFun_map_smul,neg_one_smul]
    simp only [Q,scaleNormal,charFun_map_smul,charFun_stdGaussian,smul_neg,norm_neg,
      ← Complex.exp_add,norm_smul,← Complex.ofReal_pow,mul_pow,Real.norm_eq_abs,sq_abs,
      div_pow,Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
    push_cast
    congr 1
    ring
  refine ⟨measurable_fst.neg.add measurable_snd,?_⟩
  rw [← he,Measure.conv]
  have hp := Measure.map_prod_map Q Q measurable_neg measurable_id
  rw [Measure.map_id] at hp
  rw [hp,Measure.map_map measurable_add (measurable_neg.prodMap measurable_id)]
  rfl

private theorem translate_first {d : ℕ} (Q : Measure (Point d)) [IsProbabilityMeasure Q] :
    MeasurePreserving (fun p : Point d × Point d × Point d => (p.1 + p.2.1,p.2))
      (volume.prod (Q.prod Q)) (volume.prod (Q.prod Q)) := by
  have h := measurePreserving_prodAssoc (volume : Measure (Point d)) Q Q
  exact h.comp (((measurePreserving_add_prod volume Q).prod (MeasurePreserving.id Q)).comp h.symm)

/-- Square identity for a jointly integrable test. Apply it separately
to each layer for which Fubini supplies the joint integrability hypothesis. -/
theorem scaleNormal_square (d : ℕ) (σ s : ℝ) (h : Point d → ℝ) (hm : Measurable h)
    (hi : Integrable (fun p : Point d × Point d => h p.1 * h (p.1+p.2))
      (volume.prod (scaleNormal d σ s))) :
    (∫ p : Point d × Point d, h p.1 * h (p.1+p.2) ∂volume.prod (scaleNormal d σ s)) =
      ∫ x, (∫ z, h (x+z) ∂scaleNormal d (σ / Real.sqrt 2) s)^2 := by
  let Q := scaleNormal d (σ / Real.sqrt 2) s
  let F (p : Point d × Point d) := h p.1 * h (p.1+p.2)
  let T (p : Point d × Point d × Point d) := (p.1 + p.2.1,-p.2.1 + p.2.2)
  have hT : MeasurePreserving T (volume.prod (Q.prod Q)) (volume.prod (scaleNormal d σ s)) :=
    ((MeasurePreserving.id volume).prod (scaleNormal_difference d σ s)).comp (translate_first Q)
  have hF : Measurable F :=
    (hm.comp measurable_fst).mul (hm.comp (measurable_fst.add measurable_snd))
  have he : (∫ p, F (T p) ∂volume.prod (Q.prod Q)) =
      ∫ p, F p ∂volume.prod (scaleNormal d σ s) := by
    rw [← integral_map hT.measurable.aemeasurable hF.aestronglyMeasurable,hT.map_eq]
  refine he.symm.trans ?_
  rw [integral_prod (fun p => F (T p)) (hT.integrable_comp_of_integrable hi)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [F,T,add_assoc,add_neg_cancel_left]
  rw [integral_prod_mul (fun z => h (x+z)) (fun z => h (x+z)),sq]

theorem scaleNormal_positive (d : ℕ) (σ s : ℝ) (h : Point d → ℝ) (hb : BB h)
    (hi : Integrable h volume) :
    0 ≤ ∫ x, ∫ z, h x * h (x+z) ∂scaleNormal d σ s := by
  obtain ⟨C,hC⟩ := hb.bound
  have hp : Integrable (fun p : Point d × Point d => h p.1 * h (p.1+p.2))
      (volume.prod (scaleNormal d σ s)) :=
    (hi.comp_fst _).mul_bdd (hb.meas.comp (measurable_fst.add measurable_snd)).aestronglyMeasurable
      (c := C) (ae_of_all _ fun p => hC (p.1+p.2))
  rw [← integral_prod _ hp,scaleNormal_square d σ s h hb.meas hp]
  exact integral_nonneg fun _ => sq_nonneg _

end ParticleReview
