module

public import ParticleIntrinsicReentry
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # Moments of a centred radial tail through a strict walk

When the cut contains the support of the radial factor, every rejection
has zero proposed mark. A passing proposal contributes zero in expectation
even if the auxiliary coordinate is kept. Iteration only charges the
radial second moment once per attempt.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Intrinsic
open Menu

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {f : ℝ → ℝ} {g : Y → ℝ} {a : ℝ}

private theorem tail_step_prod (hi : Integrable f radial)
    (hs : ∀ t, a ≤ tailRank t → f t = 0) (hg : Measurable g) (bg : ∀ y, |g y| ≤ 1)
    (ha : a ∈ Icc (0:ℝ) 1) (x : ℝ × Y) :
    let F := fun y : ℝ × Y => f y.1 * g y.2
    let H := fun y : ℝ × Y => F (if tailRank y.1 < a then y else x)
    Integrable H (radial.prod ν) ∧ (∫ y, H y ∂radial.prod ν) =
      (∫ t, f t ∂radial) * (∫ y, g y ∂ν) + (1-a) * F x := by
  intro F H
  let A := {t | tailRank t < a}
  have hA : MeasurableSet A := measurableSet_lt measurable_tailRank measurable_const
  have hAc : radial.real Aᶜ = 1-a := by
    rw [probReal_compl_eq_one_sub hA, (uniform_cut measurable_tailRank tailRank_map ha).1]
  have h1 : Integrable F (radial.prod ν) :=
    hi.mul_prod (.of_bound hg.aestronglyMeasurable 1 (ae_of_all _ bg))
  have h2 : Integrable (fun y : ℝ × Y => Aᶜ.indicator (fun _ => F x) y.1) (radial.prod ν) :=
    ((integrable_const _).indicator hA.compl).comp_fst _
  have he : H = fun y : ℝ × Y => F y + Aᶜ.indicator (fun _ => F x) y.1 := by
    funext y
    by_cases hy : tailRank y.1 < a
    · simp [H,A,hy]
    · simp [H,A,F,hy,hs _ (le_of_not_gt hy)]
  rw [he]
  refine ⟨h1.add h2,?_⟩
  rw [integral_add h1 h2,integral_fun_fst (Aᶜ.indicator (fun _ => F x)),probReal_univ,
    one_smul,integral_indicator_const _ hA.compl,hAc,smul_eq_mul]
  exact congrArg (· + (1-a) * F x) (integral_prod_mul f g)

private theorem tail_step (ν : Measure Y) [IsProbabilityMeasure ν]
    (hf : Measurable f) (hi : Integrable f radial)
    (hs : ∀ t, a ≤ tailRank t → f t = 0) (hg : Measurable g) (bg : ∀ y, |g y| ≤ 1)
    (ha : a ∈ Icc (0:ℝ) 1) (p : Mix.Weight) (x : ℝ × Y) :
    let F := fun y : ℝ × Y => f y.1 * g y.2
    let P := accepted radial ν tailRank a p x
    Integrable F P ∧ (∫ y, F y ∂P) =
      (∫ t, f t ∂radial) * ((p:ℝ) * (∫ y, g y ∂ν) + (1-(p:ℝ)) * g x.2) + (1-a) * F x := by
  intro F P
  let R := fun y : ℝ × Y => if tailRank y.1 < a then y else x
  have hR : Measurable R := Measurable.ite
    (measurableSet_lt (measurable_tailRank.comp measurable_fst) measurable_const)
    measurable_id measurable_const
  have hF : Measurable F := (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  have he : P = (ENNReal.ofReal (p:ℝ) • radial.prod ν +
      ENNReal.ofReal (1-(p:ℝ)) • radial.prod (Measure.dirac x.2)).map R := by
    rw [show P = _ from accepted_apply radial ν measurable_tailRank a p x,
      Mix.kernel_apply,branches,branches,Bool.cond_false,Bool.cond_true,Kernel.const_apply,
      redrawFst,Kernel.prod_apply,Kernel.const_apply,Kernel.deterministic_apply]
  obtain ⟨h1,e1⟩ := tail_step_prod (ν := ν) hi hs hg bg ha x
  obtain ⟨h2,e2⟩ := tail_step_prod (ν := Measure.dirac x.2) hi hs hg bg ha x
  rw [he,integrable_map_measure hF.aestronglyMeasurable hR.aemeasurable,
    integral_map hR.aemeasurable hF.aestronglyMeasurable]
  have H1 := h1.smul_measure (c := ENNReal.ofReal (p:ℝ)) ENNReal.ofReal_ne_top
  have H2 := h2.smul_measure (c := ENNReal.ofReal (1-(p:ℝ))) ENNReal.ofReal_ne_top
  refine ⟨H1.add_measure H2,?_⟩
  unfold R F
  rw [integral_add_measure H1 H2,integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal p.2.1,ENNReal.toReal_ofReal (sub_nonneg.mpr p.2.2),
    smul_eq_mul,smul_eq_mul,e1,e2,integral_dirac' _ _ hg.stronglyMeasurable]
  ring

private theorem iterate_tail {E : Type*} [MeasurableSpace E] (K : Kernel E E)
    [IsMarkovKernel K] (hp : ∀ k : ℕ, IsMarkovKernel (K ^ k))
    {F : E → ℝ} (hF : Measurable F) {b d : ℝ}
    (hstep : ∀ x, Integrable (fun y => F y ^ 2) (K x) ∧
      (∫ y, F y ∂K x) = b * F x ∧ (∫ y, F y ^ 2 ∂K x) ≤ F x ^ 2 + d)
    (k : ℕ) (x : E) :
    Integrable F ((K ^ k) x) ∧ Integrable (fun y => F y ^ 2) ((K ^ k) x) ∧
      (∫ y, F y ∂(K ^ k) x) = b ^ k * F x ∧
      (∫ y, F y ^ 2 ∂(K ^ k) x) ≤ F x ^ 2 + k * d := by
  have hQ : Measurable (fun y => F y ^ 2) := hF.pow_const _
  induction k with
  | zero =>
    rw [pow_zero]
    change Integrable F (Measure.dirac x) ∧ Integrable _ (Measure.dirac x) ∧
      (∫ y, F y ∂Measure.dirac x) = _ ∧ (∫ y, F y ^ 2 ∂Measure.dirac x) ≤ _
    refine ⟨integrable_dirac' hF.stronglyMeasurable (by simp),
      integrable_dirac' hQ.stronglyMeasurable (by simp),?_⟩
    simp [integral_dirac' _ _ hF.stronglyMeasurable,integral_dirac' _ _ hQ.stronglyMeasurable]
  | succ k ih =>
    have := hp k
    have h := hp (k+1)
    rw [Nat.add_comm k 1,Kernel.pow_add,pow_one] at h ⊢
    have hi : Integrable (fun y => F y ^ 2) ((K ∘ₖ (K ^ k)) x) := by
      refine (integrable_comp_iff hQ.aestronglyMeasurable).mpr
        ⟨ae_of_all _ fun y => (hstep y).1, ?_⟩
      refine (ih.2.1.add (integrable_const d)).mono'
        hQ.stronglyMeasurable.norm.integral_kernel.aestronglyMeasurable (ae_of_all _ fun y => ?_)
      simp only [Real.norm_eq_abs,show ∀ u : ℝ, |u ^ 2| = u ^ 2 from fun u => abs_of_nonneg (sq_nonneg u),abs_of_nonneg
        (integral_nonneg (μ := K y) (fun z => sq_nonneg (F z)))]
      exact (hstep y).2.2
    have h1 : Integrable F ((K ∘ₖ (K ^ k)) x) :=
      ((memLp_two_iff_integrable_sq hF.aestronglyMeasurable).mpr hi).integrable (by norm_num)
    refine ⟨h1,hi,?_,?_⟩
    · rw [Kernel.integral_comp h1]
      simp_rw [(hstep _).2.1]
      rw [integral_const_mul,ih.2.2.1,pow_add,pow_one,mul_assoc]
    · rw [Kernel.integral_comp hi]
      refine (integral_mono hi.integral_comp (ih.2.1.add (integrable_const d))
        (fun y => (hstep y).2.2)).trans ?_
      simp only [Pi.add_apply]
      rw [integral_add ih.2.1 (integrable_const _),integral_const,probReal_univ,one_smul]
      push_cast
      linarith [ih.2.2.2]

/-- For a radial tail of mean zero, only repeated rejections transmit
the first moment of the starting mark. -/
theorem weighted_walk (ν : Measure Y) [IsProbabilityMeasure ν]
    (hf : Measurable f) (hi : Integrable f radial) (h0 : (∫ t, f t ∂radial) = 0)
    (h2 : Integrable (fun t => f t ^ 2) radial)
    (hs : ∀ t, a ≤ tailRank t → f t = 0) (hg : Measurable g) (bg : ∀ y, |g y| ≤ 1)
    (ha : a ∈ Icc (0:ℝ) 1) (p : Mix.Weight) (k : ℕ) (x : ℝ × Y) :
    let F := fun y : ℝ × Y => f y.1 * g y.2
    let P := (accepted radial ν tailRank a p ^ k) x
    Integrable F P ∧ Integrable (fun y => F y ^ 2) P ∧
      (∫ y, F y ∂P) = (1-a)^k * F x ∧
      (∫ y, F y ^ 2 ∂P) ≤ F x ^ 2 + k * (∫ t, f t ^ 2 ∂radial) := by
  intro F P
  have := accepted_markov radial ν measurable_tailRank a p
  have hF : Measurable F := (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  refine iterate_tail _ (accepted_pow_markov radial ν measurable_tailRank a p) hF ?_ k x
  intro y
  have gb (u : Y) : g u ^ 2 ≤ 1 := by nlinarith [abs_le.mp (bg u)]
  have bg' (u : Y) : |g u ^ 2| ≤ 1 := by rw [abs_of_nonneg (sq_nonneg _)]; exact gb _
  have hig : Integrable (fun u => g u ^ 2) ν :=
    .of_bound (hg.pow_const 2).aestronglyMeasurable 1 (ae_of_all _ bg')
  have hμ : (∫ u, g u ^ 2 ∂ν) ≤ 1 := by simpa using integral_mono hig (integrable_const 1) gb
  have hw : (p:ℝ) * (∫ u, g u ^ 2 ∂ν) + (1-(p:ℝ)) * g y.2 ^ 2 ≤ 1 := by
    linarith [mul_le_of_le_one_right p.2.1 hμ,
      mul_le_of_le_one_right (sub_nonneg.mpr p.2.2) (gb y.2)]
  have hs' (t : ℝ) (ht : a ≤ tailRank t) : f t ^ 2 = 0 := by simp [hs _ ht]
  obtain ⟨hi',he⟩ := tail_step ν (hf.pow_const 2) h2 hs' (hg.pow_const 2) bg' ha p y
  simp only [F,mul_pow]
  refine ⟨hi',?_,he.trans_le ?_⟩
  · rw [(tail_step ν hf hi hs hg bg ha p y).2,h0,zero_mul,zero_add]
  · linarith [mul_le_of_le_one_right (integral_nonneg (μ := radial)
      fun t => sq_nonneg (f t)) hw, mul_le_of_le_one_left
      (mul_nonneg (sq_nonneg (f y.1)) (sq_nonneg (g y.2))) (sub_le_self 1 ha.1)]

end ParticleReview.Intrinsic
