module

public import ParticleSectionWords

/-! # Integrated distances between compositions at arbitrary cuts

A strict masked step contracts the prior L¹ distance by invariance.
Changing the cut costs at most three times its displacement for a unit
test. Iterating keeps the leaf error unchanged and adds the cut errors.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Growing
open Pool

variable {X W : Type} [MeasurableSpace X] [MeasurableSpace W]
    (D : Kernel X W) (Q : Kernel W X) [IsMarkovKernel D] [IsMarkovKernel Q]
    {z f g : X → ℝ} {n d : ℕ}

def realWord (z f : X → ℝ) : {d : ℕ} → (Fin d → ℝ) → X → ℝ
  | 0, _ => f
  | d+1, a => maskedStep D Q z (a 0) (realWord z f (d := d) (Fin.tail a))

omit [IsMarkovKernel D] [IsMarkovKernel Q] in
theorem wordStep_eq_realWord (z f : X → ℝ) (w : SectionWord n d) :
    wordStep D Q z f w =
      realWord D Q z (if w.1 then f else 1) (fun i => leftEdge (w.2 i)) := by
  induction d with
  | zero => rw [wordStep,realWord]
  | succ d ih =>
    rw [wordStep,realWord,ih]
    rfl

theorem realWord_unit (hz : Measurable z) (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 1) (a : Fin d → ℝ) :
    Measurable (realWord D Q z f a) ∧ ∀ x, |realWord D Q z f a x| ≤ 1 := by
  induction d with
  | zero => rw [realWord]; exact ⟨hf,hb⟩
  | succ d ih =>
    obtain ⟨hm,ht⟩ := ih (Fin.tail a)
    rw [realWord]
    exact ⟨measurable_maskedStep D Q hz _ hm, abs_maskedStep D Q hz _ ht⟩

private theorem int_unit {μ : Measure X} [IsProbabilityMeasure μ]
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) : Integrable f μ :=
  .of_bound hf.aestronglyMeasurable 1 (ae_of_all _ hb)

omit [MeasurableSpace X] in
private theorem diff_bound (hb : ∀ x, |f x| ≤ 1) (hc : ∀ x, |g x| ≤ 1) (x : X) :
    |f x - g x| ≤ 2 :=
  (abs_sub _ _).trans ((add_le_add (hb x) (hc x)).trans_eq (by norm_num))

private theorem mean_diff (μ : Measure X) [IsProbabilityMeasure μ]
    (hz : Measurable z) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (hg : Measurable g) (hc : ∀ x, |g x| ≤ 1) (a : ℝ) (x : X) :
    |sectionMean μ z a f x - sectionMean μ z a g x| ≤
      sectionMean μ z a (fun y => |f y - g y|) x := by
  have hs : MeasurableSet {y | z y < a} := measurableSet_lt hz measurable_const
  have hp : 0 ≤ mass μ z a := integral_nonneg fun _ => by split <;> simp
  have hi : Integrable (fun y => if z y < a then f y else 0) μ :=
    (int_unit hf hb).indicator hs
  have hj : Integrable (fun y => if z y < a then g y else 0) μ :=
    (int_unit hg hc).indicator hs
  unfold sectionMean
  split
  · exact le_rfl
  rw [← sub_div,abs_div,abs_of_nonneg hp,← integral_sub hi hj]
  refine div_le_div_of_nonneg_right (abs_integral_le_integral_abs.trans_eq ?_) hp
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : z y < a <;> simp [hy]

private theorem masked_diff (hz : Measurable z) (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 1) (hg : Measurable g) (hc : ∀ x, |g x| ≤ 1) (a : ℝ) (x : X) :
    |maskedStep D Q z a f x - maskedStep D Q z a g x| ≤
      maskedStep D Q z a (fun y => |f y - g y|) x := by
  have hi {u : X → ℝ} {B : ℝ} (hu : Measurable u) (hB : ∀ y, |u y| ≤ B) :
      Integrable (fun w => sectionMean (Q w) z a u x) (D x) :=
    .of_bound ((measurable_sectionMean Q hz hu a).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable B
        (ae_of_all _ fun w => abs_sectionMean_le (Q w) hz hB a x)
  unfold maskedStep
  split
  · unfold sectionStep
    rw [← integral_sub (hi hf hb) (hi hg hc)]
    exact abs_integral_le_integral_abs.trans (integral_mono ((hi hf hb).sub (hi hg hc)).abs
      (hi (continuous_abs.measurable.comp (hf.sub hg))
        (B := 2) (fun y => by simpa using diff_bound hb hc y))
      (fun w => mean_diff (Q w) hz hf hb hg hc a x))
  simp

variable {D Q} {π : Measure X} {ν : Measure W} [IsProbabilityMeasure π] [IsProbabilityMeasure ν]

theorem maskedStep_contract (h : (π ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q)
    (hz : Measurable z) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (hg : Measurable g) (hc : ∀ x, |g x| ≤ 1) (a : ℝ) :
    (∫ x, |maskedStep D Q z a f x - maskedStep D Q z a g x| ∂π) ≤
      ∫ x, |f x - g x| ∂π := by
  let u (x) := |f x - g x|
  have hm : Measurable u := continuous_abs.measurable.comp (hf.sub hg)
  have hu (x) : |u x| ≤ 2 := by simpa [u] using diff_bound hb hc x
  have hi : Integrable (maskedStep D Q z a u) π := by
    refine .of_bound (measurable_maskedStep D Q hz a hm).aestronglyMeasurable 2
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, maskedStep]
    split
    · exact abs_expect_le (D x) fun w => abs_sectionMean_le (Q w) hz hu a x
    norm_num
  refine (integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg _) hi
    (ae_of_all _ (masked_diff D Q hz hf hb hg hc a))).trans ?_
  change (∫ x, {x | z x < a}.indicator (sectionStep D Q z a u) x ∂π) ≤ ∫ x, u x ∂π
  rw [integral_indicator (measurableSet_lt hz measurable_const), sectionStep_invariant h hz hm hu]
  exact setIntegral_le_integral ((int_unit hf hb).sub (int_unit hg hc)).abs
    (ae_of_all _ fun x => abs_nonneg _)

private theorem cut_cost (h : (π ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q)
    (hz : Measurable z) (hu : π.map z = unitDraw) (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 1) {a b : ℝ} (hab : a ≤ b) :
    (∫ x, |maskedStep D Q z b f x - maskedStep D Q z a f x| ∂π) ≤ 3 * (b-a) := by
  have hi : Integrable (strip z a b) π := int_unit (measurable_strip hz a b) (abs_strip_le _ _ _)
  have hj : Integrable (maskedStep D Q z b (strip z a b)) π :=
    int_unit (measurable_maskedStep D Q hz b (measurable_strip hz a b))
      (abs_maskedStep D Q hz b (abs_strip_le _ _ _))
  have ht : (∫ x, maskedStep D Q z b (strip z a b) x ∂π) ≤ b-a := by
    have hx := sectionStep_strip_integral h hz hu hab
    rw [← integral_indicator (measurableSet_lt hz measurable_const)] at hx
    exact hx
  refine (integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg _)
    (hi.add (hj.const_mul 2)) (ae_of_all _ fun x => ?_)).trans ?_
  · have hp := (sectionStep_strip_mem D Q hz a b x).1
    simp only [Pi.add_apply]
    by_cases ha : z x < a
    · simp only [maskedStep,ite_eq_left ha,ite_eq_left (ha.trans_le hab)]
      rw [show strip z a b x = 0 from ite_eq_right (fun h => ha.not_ge h.1),zero_add]
      exact sectionStep_strip_le D Q hz hf hb le_rfl hab le_rfl x
    by_cases hx : z x < b
    · have hc := abs_maskedStep D Q hz b hb x
      simp only [maskedStep,ite_eq_left hx,ite_eq_right ha,sub_zero] at hc ⊢
      rw [show strip z a b x = 1 from ite_eq_left ⟨not_lt.mp ha,hx⟩]
      exact hc.trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) hp))
    simp [maskedStep,strip,hx,ha]
  simp only [Pi.add_apply]
  rw [integral_add hi (hj.const_mul 2), integral_const_mul]
  linarith [strip_uniform hz hu hab]

theorem maskedStep_cost (h : (π ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q)
    (hz : Measurable z) (hu : π.map z = unitDraw) (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 1) (a b : ℝ) :
    (∫ x, |maskedStep D Q z a f x - maskedStep D Q z b f x| ∂π) ≤ 3 * |a-b| := by
  rcases le_total b a with hba|hab
  · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    exact cut_cost h hz hu hf hb hba
  simp_rw [abs_sub_comm (maskedStep D Q z a f _), abs_sub_comm a,
    abs_of_nonneg (sub_nonneg.mpr hab)]
  exact cut_cost h hz hu hf hb hab

variable {a b : Fin d → ℝ} {Δ : ℝ}

theorem realWord_l1_leaf (h : (π ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q)
    (hz : Measurable z) (hu : π.map z = unitDraw) (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 1) (hg : Measurable g) (hc : ∀ x, |g x| ≤ 1)
    (hab : ∀ i, |a i - b i| ≤ Δ) :
    (∫ x, |realWord D Q z f a x - realWord D Q z g b x| ∂π) ≤
      (∫ x, |f x - g x| ∂π) + 4 * d * Δ := by
  induction d with
  | zero => simp [realWord]
  | succ d ih =>
    let u := realWord D Q z f (Fin.tail a)
    let v := realWord D Q z g (Fin.tail b)
    obtain ⟨hm,ht⟩ := realWord_unit D Q hz hf hb (Fin.tail a)
    obtain ⟨hn,hs⟩ := realWord_unit D Q hz hg hc (Fin.tail b)
    have hi : Integrable (maskedStep D Q z (a 0) u) π :=
      int_unit (measurable_maskedStep D Q hz _ hm) (abs_maskedStep D Q hz _ ht)
    have hj (s : ℝ) : Integrable (maskedStep D Q z s v) π :=
      int_unit (measurable_maskedStep D Q hz _ hn) (abs_maskedStep D Q hz _ hs)
    rw [realWord,realWord]
    refine (integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg _)
      (((hi.sub (hj (a 0))).abs).add (((hj (a 0)).sub (hj (b 0))).abs))
      (ae_of_all _ fun x => abs_sub_le _ _ _)).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add (hi.sub (hj (a 0))).abs ((hj (a 0)).sub (hj (b 0))).abs]
    have htail := ih (a := Fin.tail a) (b := Fin.tail b) (fun i => hab i.succ)
    refine (add_le_add ((maskedStep_contract h hz hm ht hn hs (a 0)).trans htail)
      (maskedStep_cost h hz hu hn hs (a 0) (b 0))).trans ?_
    rw [Nat.cast_succ]
    linarith [hab 0,abs_nonneg (a 0 - b 0)]

theorem realWord_l1 (h : (π ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q)
    (hz : Measurable z) (hu : π.map z = unitDraw) (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 1) (hab : ∀ i, |a i - b i| ≤ Δ) :
    (∫ x, |realWord D Q z f a x - realWord D Q z f b x| ∂π) ≤ 4 * d * Δ := by
  simpa only [sub_self, abs_zero, integral_zero, zero_add] using
    realWord_l1_leaf h hz hu hf hb hf hb hab

theorem realWord_half_sq_leaf (h : (π ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q)
    (hz : Measurable z) (hu : π.map z = unitDraw) (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 1) (hg : Measurable g) (hc : ∀ x, |g x| ≤ 1)
    (hab : ∀ i, |a i - b i| ≤ Δ) :
    (∫ x, ((realWord D Q z f a x - realWord D Q z g b x) / 2)^2 ∂π) ≤
      (∫ x, |f x - g x| ∂π) / 2 + 2 * d * Δ := by
  obtain ⟨hm,ht⟩ := realWord_unit D Q hz hf hb a
  obtain ⟨hn,hs⟩ := realWord_unit D Q hz hg hc b
  have hi : Integrable (fun x => |realWord D Q z f a x - realWord D Q z g b x|) π :=
    ((int_unit hm ht).sub (int_unit hn hs)).abs
  refine (integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _)
    (hi.div_const 2) (ae_of_all _ fun x => ?_)).trans ?_
  · rw [← sq_abs, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact pow_le_of_le_one (by positivity)
      ((div_le_one (by norm_num : (0:ℝ) < 2)).mpr (diff_bound ht hs x)) (by decide)
  rw [integral_div]
  linarith [realWord_l1_leaf h hz hu hf hb hg hc hab]

theorem realWord_half_sq (h : (π ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q)
    (hz : Measurable z) (hu : π.map z = unitDraw) (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 1) (hab : ∀ i, |a i - b i| ≤ Δ) :
    (∫ x, ((realWord D Q z f a x - realWord D Q z f b x) / 2)^2 ∂π) ≤ 2 * d * Δ := by
  simpa only [sub_self, abs_zero, integral_zero, zero_div, zero_add] using
    realWord_half_sq_leaf h hz hu hf hb hf hb hab

end ParticleReview.Growing
