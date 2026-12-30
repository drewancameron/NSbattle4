module

public import ParticleSectionMaxLp
import Mathlib.Analysis.Convex.Integral

/-! # One maximal envelope after a common random section draw -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
namespace ParticleReview.Pool

variable {X W : Type} [MeasurableSpace X] [MeasurableSpace W]
    (D : Kernel X W) (Q : Kernel W X) [IsMarkovKernel D] [IsMarkovKernel Q]
    {z f : X → ℝ} {B : ℝ}

/-- Average the section maxima over the auxiliary given the seed. -/
def maxStep (z f : X → ℝ) (x : X) := ∫ w, sectionMax (Q w) z f x ∂D x

omit [IsMarkovKernel Q] in
theorem measurable_maxStep (hz : Measurable z) (hf : Measurable f) :
    Measurable (maxStep D Q z f) :=
  ((measurable_sectionMax Q hz hf).stronglyMeasurable.integral_kernel_prod_right'
    (κ := D)).measurable

omit [IsMarkovKernel D] [IsMarkovKernel Q] in
theorem maxStep_nonneg (z : X → ℝ) (h0 : 0 ≤ f) : 0 ≤ maxStep D Q z f :=
  fun x => integral_nonneg fun _ => (h0 x).trans (le_sectionMax _ _ _ _)

private theorem section_abs (μ : Measure X) [IsProbabilityMeasure μ]
    (hz : Measurable z) (h0 : 0 ≤ f) (hb : ∀ x, |f x| ≤ B) (x : X) :
    |sectionMax μ z f x| ≤ B := by
  rw [abs_of_nonneg ((h0 x).trans (le_sectionMax μ z f x))]
  exact sectionMax_le _ hz hb x

theorem maxStep_bound (hz : Measurable z) (h0 : 0 ≤ f) (hb : ∀ x, |f x| ≤ B)
    (x : X) : |maxStep D Q z f x| ≤ B :=
  abs_expect_le (D x) (fun w => section_abs (Q w) hz h0 hb x)

/-- One deterministic test suffices for every pool size and the exact step.
For strict seeds the atom hypothesis is vacuous. -/
theorem maxStep_dominates (hz : Measurable z) (hf : Measurable f)
    (h0 : 0 ≤ f) (hb : ∀ x, |f x| ≤ B) {a : ℝ} {x : X} (hx : z x ≤ a)
    (ha : z x = a → ∀ᵐ w ∂D x, Q w {y | z y = a} = 0) :
    sectionStep D Q z a f x ≤ maxStep D Q z f x ∧
    ∀ m, step D Q m z a f x ≤ maxStep D Q z f x := by
  have hi : Integrable (fun w => sectionMax (Q w) z f x) (D x) :=
    .of_bound ((measurable_sectionMax Q hz hf).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable B
      (ae_of_all _ fun w => section_abs _ hz h0 hb x)
  have hj : Integrable (fun w => sectionMean (Q w) z a f x) (D x) :=
    .of_bound ((measurable_sectionMean Q hz hf a).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable B
      (ae_of_all _ fun w => abs_sectionMean_le _ hz hb a x)
  have hs : ∀ᵐ w ∂D x, sectionMean (Q w) z a f x ≤ sectionMax (Q w) z f x := by
    by_cases he : z x = a
    · exact (ha he).mono fun _ hw => sectionMean_le_sectionMax _ hz hf hb hx (fun _ => hw)
    · exact ae_of_all _ fun _ => sectionMean_le_sectionMax _ hz hf hb hx (fun h => (he h).elim)
  refine ⟨integral_mono_ae hj hi hs, fun m =>
    integral_mono_ae (integrable_conditional D Q m hz hf hb a x) hi (hs.mono fun w hw => ?_)⟩
  have hq : mass (Q w) z a ∈ Icc (0:ℝ) 1 := by
    have h : mass (Q w) z a = (Q w).real {y | z y < a} :=
      integral_indicator_one (measurableSet_lt hz measurable_const)
    rw [h]
    exact ⟨measureReal_nonneg,measureReal_le_one⟩
  have hh := hold_bounds m hq
  have hl := (pow_nonneg (sub_nonneg.mpr hq.2) m).trans hh.1
  change op (Q w) m z a f x ≤ sectionMax (Q w) z f x
  linarith [op_bias (Q w) m hz hf hb a x, mul_le_mul_of_nonneg_left
    (le_sectionMax (Q w) z f x) hl,mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hh.2)]

variable {ρ : Measure X} {ν : Measure W} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {p q : ℝ}

theorem bounded_rpow_integrable (μ : Measure X) [IsProbabilityMeasure μ]
    (hp : 0 ≤ p) (hf : Measurable f) (h0 : 0 ≤ f) (hb : ∀ x, |f x| ≤ B) :
    Integrable (fun x => f x ^ p) μ := by
  refine .of_bound (hf.pow_const _).aestronglyMeasurable (B^p) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg (h0 x) p)]
  exact rpow_le_rpow (h0 x) ((le_abs_self _).trans (hb x)) hp

theorem bounded_rpow_jensen (μ : Measure X) [IsProbabilityMeasure μ]
    (hp : 1 ≤ p) (hf : Measurable f) (h0 : 0 ≤ f) (hb : ∀ x, |f x| ≤ B) :
    (∫ x, f x ∂μ) ^ p ≤ ∫ x, f x ^ p ∂μ := by
  have h := zero_le_one.trans hp
  exact (convexOn_rpow hp).map_integral_le
    (continuous_id.rpow_const (fun _ => Or.inr h)).continuousOn isClosed_Ici
    (ae_of_all _ h0) (.of_bound hf.aestronglyMeasurable B (ae_of_all _ hb))
    (bounded_rpow_integrable μ h hf h0 hb)

/-- The prior Lᵖ cost of the envelope needs no positive lower bound on
the sections and no independence between seed and auxiliary. -/
theorem maxStep_lp (h : (ρ ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q) (hp : p.HolderConjugate q)
    (hz : Measurable z) (hf : Measurable f) (h0 : 0 ≤ f) (hb : ∀ x, |f x| ≤ B) :
    (∫ x, maxStep D Q z f x ^ p ∂ρ) ≤ q ^ p * ∫ x, f x ^ p ∂ρ := by
  let g (t : X × W) := sectionMax (Q t.2) z f t.1
  have hg : Measurable g := measurable_sectionMax Q hz hf
  have hn : 0 ≤ g := fun t => (h0 _).trans (le_sectionMax _ _ _ _)
  have gb (t) : |g t| ≤ B := section_abs _ hz h0 hb _
  have rb (u : ℝ) (hu : 0 ≤ u) (hb : |u| ≤ B) : |u ^ p| ≤ B ^ p := by
    rw [abs_of_nonneg (rpow_nonneg hu _)]
    exact rpow_le_rpow hu ((le_abs_self _).trans hb) hp.pos.le
  have hs := hg.pow_const p
  have hs' : Integrable (fun x => ∫ w, g (x,w) ^ p ∂D x) ρ :=
    .of_bound (hs.stronglyMeasurable.integral_kernel_prod_right' (κ := D)).aestronglyMeasurable
      (B^p) (ae_of_all _ fun x => abs_expect_le (D x) (fun w => rb _ (hn (x,w)) (gb _)))
  have hm : Measurable (fun t : X × W => f t.1 ^ p) := (hf.comp measurable_fst).pow_const _
  have hb' (t : X × W) := rb _ (h0 t.1) (hb t.1)
  have hk := joint_integral h hm hb'
  simp only [integral_const,probReal_univ,one_smul] at hk
  have hi : Integrable (fun w => ∫ x, f x ^ p ∂Q w) ν :=
    .of_bound (hf.pow_const p).stronglyMeasurable.integral_kernel.aestronglyMeasurable
      (B^p) (ae_of_all _ fun w => abs_expect_le (Q w) (fun x => rb _ (h0 x) (hb _)))
  rw [hk,← integral_const_mul]
  refine (integral_mono_of_nonneg (ae_of_all _ fun x =>
    rpow_nonneg (maxStep_nonneg D Q z h0 x) p) hs' (ae_of_all _ fun x =>
      bounded_rpow_jensen (D x) hp.lt.le (hg.comp (measurable_const.prodMk measurable_id))
        (fun w => hn (x,w)) (fun w => gb (x,w)))).trans ?_
  rw [joint_integral h hs (fun t => rb _ (hn t) (gb t))]
  exact integral_mono_of_nonneg (ae_of_all _ fun w => integral_nonneg fun x =>
    rpow_nonneg (hn (x,w)) p) (hi.const_mul _) (ae_of_all _ fun w =>
      sectionMax_lp (Q w) hp hz hf h0 hb)

end ParticleReview.Pool
