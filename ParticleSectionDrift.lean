module

public import ParticleSectionWords
public import ParticleSectionPrediction
public import ParticleSectionFluid

/-! # Predictable drift and rank at the realised cut

Round only the argument of the masked historical test. The conditional
law still uses the true cutoff and all N−1 survivors. Use the same cell
for its count comparison, so no change of measure on the random cloud
or positive lower bound for a section is required. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
namespace ParticleReview.Growing
open Pool

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {ν : Measure W} [IsProbabilityMeasure ν]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z f : X → ℝ} {F : ℝ → X → Ω → X} {n j d : ℕ}
    {t : Slice.Past X n j} {B H : ℝ}

/-- One law at every eligible seed. No test is chosen by the parent draw. -/
def SectionLaw (μ : Measure Ω) (D : Kernel X W) (Q : Kernel W X)
    (z : X → ℝ) (F : ℝ → X → Ω → X) : Prop :=
  ∀ a x, z x ≤ a → ∀ (g : X → ℝ) (b : ℝ), Measurable g → (∀ y, |g y| ≤ b) →
    (∫ e, g (F a x e) ∂μ) = sectionStep D Q z a g x

omit [MeasurableSpace X] in
private theorem record_diff {g u : X → ℝ} (z : X → ℝ) (t : Slice.Past X n j)
    (h : ∀ x, |f x - g x| ≤ 4 * u x) :
    |recordSum z f t - recordSum z g t| ≤ 4 * recordSum z u t := by
  simp only [recordSum,add_sub_add_comm,← Finset.sum_sub_distrib,mul_add,Finset.mul_sum]
  exact (abs_add_le _ _).trans (add_le_add
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => h _))
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => h _)))

theorem MeshGood.round (hm : MeshGood D Q z t B)
    (hz : Measurable z) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    {a : ℝ} {i : SectionCell n} (ha : a ∈ Icc (leftEdge i) (rightEdge i)) :
    |recordSum z (maskedStep D Q z a f) t -
      recordSum z (maskedStep D Q z (leftEdge i) f) t| ≤ 4 * B :=
  (record_diff z t (maskedStep_cell D Q hz hf hb ha)).trans
    (mul_le_mul_of_nonneg_left (hm.1 i) (by norm_num))

/-- A single cell chosen before the mark controls the actual birth prediction. -/
theorem MeshGood.predict (hm : MeshGood D Q z t B) (ho : PastOrdered z t)
    (hz : Measurable z) (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    (hl : SectionLaw μ D Q z F) (o : OrderCode n)
    {i : SectionCell n} (hi : cut z t.2 o ∈ Icc (leftEdge i) (rightEdge i))
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    |population n * directPrediction μ z F f t.2 -
      recordSum z (maskedStep D Q z (leftEdge i) f) t| ≤ 1 + 5 * B := by
  refine (abs_sub_le _ (recordSum z (maskedStep D Q z (cut z t.2 o) f) t) _).trans
    ((add_le_add (ho.prediction_error hz hF hl hf hb o) (hm.round hz hf hb hi)).trans ?_)
  linarith [hm.2 (cut z t.2 o)]

/-- Maximum over the finite family at one depth, including the count leaf. -/
def wordError (π : Measure X) (D : Kernel X W) (Q : Kernel W X) (z f : X → ℝ)
    (t : Slice.Past X n j) (d : ℕ) :=
  ⨆ w : SectionWord n d, |recordSum z (wordStep D Q z f w) t -
    fluid π z n j (wordStep D Q z f w)|

omit [IsMarkovKernel D] [IsMarkovKernel Q] [IsProbabilityMeasure π] in
theorem wordError_le (π : Measure X) (D : Kernel X W) (Q : Kernel W X)
    (z f : X → ℝ) (t : Slice.Past X n j) (w : SectionWord n d) :
    |recordSum z (wordStep D Q z f w) t - fluid π z n j (wordStep D Q z f w)| ≤
      wordError π D Q z f t d :=
  le_ciSup (f := fun v : SectionWord n d => |recordSum z (wordStep D Q z f v) t -
    fluid π z n j (wordStep D Q z f v)|) (Set.finite_range _).bddAbove w

omit [IsMarkovKernel D] [IsMarkovKernel Q] [IsProbabilityMeasure π] in
theorem wordError_nonneg (π : Measure X) (D : Kernel X W) (Q : Kernel W X)
    (z f : X → ℝ) (t : Slice.Past X n j) (d : ℕ) :
    0 ≤ wordError π D Q z f t d :=
  (abs_nonneg _).trans (wordError_le π D Q z f t (Classical.arbitrary (SectionWord n d)))

theorem MeshGood.count (hm : MeshGood D Q z t B) (ho : PastOrdered z t)
    (π : Measure X) (hz : Measurable z) (f : X → ℝ) (o : OrderCode n)
    {i : SectionCell n} (hi : cut z t.2 o ∈ Icc (leftEdge i) (rightEdge i)) :
    |fluid π z n j (fun x => if z x < leftEdge i then 1 else 0) - population n| ≤
      wordError π D Q z f t 1 + (1 + 5 * B) := by
  let c (a : ℝ) (x : X) : ℝ := if z x < a then 1 else 0
  have e (a : ℝ) : maskedStep D Q z a (fun _ => 1) = c a := by
    funext x
    simp only [maskedStep,sectionStep_one,c]
  have hu := hm.round hz (f := fun _ => 1) measurable_const (by simp) hi
  rw [e,e] at hu
  let w : SectionWord n 0 := (false,Fin.elim0)
  have he := wordError_le π D Q z f t (d := 1) (w.1, Fin.cons i w.2)
  rw [wordStep_cons D Q z f i w,show wordStep D Q z f w = (fun _ => 1) by
    rw [wordStep]; rfl,e] at he
  rw [abs_sub_comm] at he hu
  refine (abs_sub_le _ (recordSum z (c (leftEdge i)) t) _).trans (add_le_add he
    ((abs_sub_le _ (recordSum z (c (cut z t.2 o)) t) _).trans
      ((add_le_add hu (ho.count_error o)).trans ?_)))
  linarith [hm.2 (cut z t.2 o)]

theorem MeshGood.rank (hm : MeshGood D Q z t B) (ho : PastOrdered z t)
    (hz : Measurable z) (hu : π.map z = unitDraw) (f : X → ℝ) (o : OrderCode n)
    (ha : cut z t.2 o ∈ Icc (0:ℝ) 1) :
    |cut z t.2 o - radius n j| * population n ≤
      wordError π D Q z f t 1 + (2 + 5 * B) := by
  obtain ⟨i,hi⟩ := section_cell ha n
  have hn : 0 < population n := by unfold population; positivity
  have hi' : leftEdge i ∈ Icc (0:ℝ) 1 :=
    ⟨by unfold leftEdge; positivity,hi.1.trans ha.2⟩
  have hc := (fluid_radius_le hz hu hi' n j).trans (hm.count ho π hz f o hi)
  have hd : |cut z t.2 o - leftEdge i| * population n ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hi.1)]
    refine (mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mpr hi.2) hn.le).trans ?_
    have h1 : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
    field_simp
    exact h1
  refine (mul_le_mul_of_nonneg_right (abs_sub_le _ (leftEdge i) _) hn.le).trans ?_
  rw [add_mul]
  linarith

def driftFactor (H : ℝ) := 2 * Real.exp H + 2

theorem MeshGood.drift (hm : MeshGood D Q z t B) (ho : PastOrdered z t)
    (h : (π ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q) (hz : Measurable z) (hu : π.map z = unitDraw)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    (hl : SectionLaw μ D Q z F) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (o : OrderCode n) (ha : cut z t.2 o ∈ Icc (0:ℝ) 1) (hj : j / population n ≤ H)
    {R : ℝ} (hR : 1 + 5 * B ≤ R) (w : SectionWord n d) :
    |directPrediction μ z F (wordStep D Q z f w) t.2 -
      inflow π z n j (wordStep D Q z f w)| ≤
    driftFactor H / population n * (wordError π D Q z f t (d+1) +
      wordError π D Q z f t 1 + R) := by
  obtain ⟨i,hi⟩ := section_cell ha n
  have hn : 0 < population n := by unfold population; positivity
  have hi' : leftEdge i ∈ Icc (0:ℝ) 1 :=
    ⟨by unfold leftEdge; positivity,hi.1.trans ha.2⟩
  obtain ⟨hg,hg'⟩ := wordStep_unit D Q hz hf hb w
  have h1 := (hm.predict ho hz hF hl o hi hg hg').trans hR
  have h2 := wordError_le π D Q z f t (d := d+1) (w.1,Fin.cons i w.2)
  rw [wordStep_cons D Q z f i w] at h2
  have h3 := (fluid_sectionStep_le h hz hu hi' hg hg' n j).trans (mul_le_mul
    (add_le_add_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hj) zero_le_two) _)
    ((hm.count ho π hz f o hi).trans (add_le_add le_rfl hR)) (abs_nonneg _) (by positivity))
  rw [div_mul_eq_mul_div, le_div_iff₀' hn,← abs_of_pos hn,← abs_mul,mul_sub]
  refine le_trans (abs_sub_le _ (recordSum z (maskedStep D Q z (leftEdge i)
    (wordStep D Q z f w)) t) _) ((add_le_add h1 ((abs_sub_le _
      (fluid π z n j (maskedStep D Q z (leftEdge i) (wordStep D Q z f w))) _).trans
    (add_le_add h2 h3))).trans ?_)
  have he := wordError_nonneg π D Q z f t (d+1)
  have he' := wordError_nonneg π D Q z f t 1
  unfold driftFactor
  nlinarith [Real.exp_pos H]

end ParticleReview.Growing
