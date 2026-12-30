module

public import ParticleSectionMetric
public import ParticleSectionMaxMix

/-! # Sparse terminal marks under arbitrary section words

Strict masks give domination at every seed without a rank-atom
assumption. One iterated envelope covers all words of a fixed depth.
Balance controls each word's second moment independently of depth.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace ParticleReview.Growing
open Pool

variable {X W : Type} [MeasurableSpace X] [MeasurableSpace W]
    (D : Kernel X W) (Q : Kernel W X) [IsMarkovKernel D] [IsMarkovKernel Q]
    {z g E : X → ℝ} {d : ℕ}

omit [MeasurableSpace X] in
private theorem abs_unit (h0 : 0 ≤ E) (h1 : ∀ x, E x ≤ 1) (x : X) : |E x| ≤ 1 :=
  (abs_of_nonneg (h0 x)).trans_le (h1 x)

theorem maxStep_iterate_unit (hz : Measurable z) (hE : Measurable E) (h0 : 0 ≤ E)
    (h1 : ∀ x, E x ≤ 1) (d : ℕ) :
    Measurable ((maxStep D Q z)^[d] E) ∧ 0 ≤ (maxStep D Q z)^[d] E ∧
      ∀ x, (maxStep D Q z)^[d] E x ≤ 1 := by
  induction d with
  | zero => exact ⟨hE,h0,h1⟩
  | succ d ih =>
    obtain ⟨hm,hn,hb⟩ := ih
    rw [Function.iterate_succ_apply']
    exact ⟨measurable_maxStep D Q hz hm,maxStep_nonneg D Q z hn,fun x =>
      (le_abs_self _).trans (maxStep_bound D Q hz hn (abs_unit hn hb) x)⟩

theorem maskedStep_dominated (hz : Measurable z) (hE : Measurable E) (h0 : 0 ≤ E)
    (h1 : ∀ x, E x ≤ 1) (hdom : ∀ x, |g x| ≤ E x) (a : ℝ) (x : X) :
    |maskedStep D Q z a g x| ≤ maxStep D Q z E x := by
  have hb := abs_unit h0 h1
  unfold maskedStep
  split
  next hx =>
    refine le_trans ?_ (maxStep_dominates D Q hz hE h0 hb hx.le
      (fun h => (hx.ne h).elim)).1
    have hi : Integrable (fun w => sectionMean (Q w) z a E x) (D x) :=
      .of_bound ((measurable_sectionMean Q hz hE a).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
        (ae_of_all _ fun w => abs_sectionMean_le (Q w) hz hb a x)
    refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
      (ae_of_all _ fun _ => abs_nonneg _) hi (ae_of_all _ fun w => ?_))
    have hm : 0 ≤ mass (Q w) z a := integral_nonneg fun _ => by split <;> simp
    have he : Integrable E (Q w) := .of_bound hE.aestronglyMeasurable 1 (ae_of_all _ hb)
    have hj : Integrable (fun y => if z y < a then E y else 0) (Q w) :=
      he.indicator (measurableSet_lt hz measurable_const)
    unfold sectionMean
    dsimp only
    split
    · exact hdom _
    rw [abs_div,abs_of_nonneg hm]
    refine div_le_div_of_nonneg_right (abs_integral_le_integral_abs.trans
      (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hj
        (ae_of_all _ fun y => ?_))) hm
    dsimp only
    split <;> simp [hdom]
  · rw [abs_zero]
    exact maxStep_nonneg D Q z h0 x

theorem realWord_dominated (hz : Measurable z) (hE : Measurable E) (h0 : 0 ≤ E)
    (h1 : ∀ x, E x ≤ 1) (hdom : ∀ x, |g x| ≤ E x) (w : Fin d → ℝ) (x : X) :
    |realWord D Q z g w x| ≤ (maxStep D Q z)^[d] E x := by
  induction d generalizing x with
  | zero => rw [realWord]; exact hdom _
  | succ d ih =>
    obtain ⟨hm,hn,hb⟩ := maxStep_iterate_unit D Q hz hE h0 h1 d
    rw [realWord, Function.iterate_succ_apply']
    exact maskedStep_dominated D Q hz hm hn hb (ih (Fin.tail w)) _ _

variable {D Q} {π : Measure X} [IsProbabilityMeasure π] {ν : Measure W} [IsProbabilityMeasure ν]

theorem realWord_l1_bound (h : (π ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q)
    (hz : Measurable z) (hg : Measurable g) (hb : ∀ x, |g x| ≤ 1) (w : Fin d → ℝ) :
    (∫ x, |realWord D Q z g w x| ∂π) ≤ ∫ x, |g x| ∂π := by
  induction d with
  | zero => rw [realWord]
  | succ d ih =>
    obtain ⟨hm,ht⟩ := realWord_unit D Q hz hg hb (Fin.tail w)
    rw [realWord]
    refine le_trans ?_ (ih (Fin.tail w))
    have hz' (a : ℝ) (x : X) : maskedStep D Q z a (fun _ => 0) x = 0 := by
      simp [maskedStep,sectionStep,sectionMean]
    simpa only [hz',sub_zero] using maskedStep_contract h hz hm ht
      (g := fun _ => 0) measurable_const (by simp) (w 0)

theorem realWord_sq_bound (h : (π ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q)
    (hz : Measurable z) (hg : Measurable g) (hb : ∀ x, |g x| ≤ 1) (w : Fin d → ℝ) :
    (∫ x, realWord D Q z g w x ^ 2 ∂π) ≤ ∫ x, |g x| ∂π := by
  obtain ⟨hm,ht⟩ := realWord_unit D Q hz hg hb w
  have hi : Integrable (realWord D Q z g w) π :=
    .of_bound hm.aestronglyMeasurable 1 (ae_of_all _ ht)
  refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hi.abs
    (ae_of_all _ fun x => ?_)) (realWord_l1_bound h hz hg hb w)
  dsimp only
  rw [← sq_abs,sq]
  exact mul_le_of_le_one_right (abs_nonneg _) (ht x)

theorem realWord_sq_of_envelope (h : (π ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q)
    (hz : Measurable z) (hg : Measurable g) (hE : Measurable E) (h0 : 0 ≤ E)
    (h1 : ∀ x, E x ≤ 1) (hdom : ∀ x, |g x| ≤ E x) {s : ℝ}
    (hs : (∫ x, E x ∂π) ≤ s) (w : Fin d → ℝ) :
    (∫ x, realWord D Q z g w x ^ 2 ∂π) ≤ s := by
  have hi : Integrable E π := .of_bound hE.aestronglyMeasurable 1 (ae_of_all _ (abs_unit h0 h1))
  exact (realWord_sq_bound h hz hg (fun x => (hdom x).trans (h1 x)) w).trans
    ((integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hi (ae_of_all _ hdom)).trans hs)

theorem maxStep_iterate_integral (h : (π ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q)
    (hz : Measurable z) (hE : Measurable E) (h0 : 0 ≤ E) (h1 : ∀ x, E x ≤ 1) (d : ℕ) :
    (∫ x, (maxStep D Q z)^[d] E x ∂π) ≤ 2^d * Real.sqrt (∫ x, E x ∂π) := by
  have hs (j : ℕ) : (∫ x, ((maxStep D Q z)^[j] E x)^2 ∂π) ≤
      (2^j:ℝ)^2 * ∫ x, E x ∂π := by
    induction j with
    | zero =>
      simp only [Function.iterate_zero_apply, pow_zero, one_pow, one_mul]
      have hi : Integrable E π :=
        .of_bound hE.aestronglyMeasurable 1 (ae_of_all _ (abs_unit h0 h1))
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hi (ae_of_all _ fun x => ?_)
      dsimp only
      rw [sq]
      exact mul_le_of_le_one_right (h0 x) (h1 x)
    | succ j ih =>
      obtain ⟨hm,hn,hb⟩ := maxStep_iterate_unit D Q hz hE h0 h1 j
      have hp := maxStep_lp h Real.HolderConjugate.two_two hz hm hn (abs_unit hn hb)
      simp only [Real.rpow_two] at hp
      rw [Function.iterate_succ_apply']
      refine hp.trans ((mul_le_mul_of_nonneg_left ih (sq_nonneg _)).trans_eq ?_)
      ring
  obtain ⟨hm,hn,hb⟩ := maxStep_iterate_unit D Q hz hE h0 h1 d
  have hj := bounded_rpow_jensen π (by norm_num : (1:ℝ) ≤ 2) hm hn (abs_unit hn hb)
  simp only [Real.rpow_two] at hj
  apply (sq_le_sq₀ (integral_nonneg hn) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (integral_nonneg h0)]
  exact hj.trans (hs d)

end ParticleReview.Growing
