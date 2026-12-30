module

public import ParticleSectionScale
public import ParticleSectionStrip
public import ParticleSectionTail

/-! # A simultaneous mesh for exact shared-section predictions

Each cell has a single nonnegative weight independent of the mark. Its
two terms pay for changes to the strict mask and to the conditional mean.
The last cell starts at one so rank one needs no exceptional rule. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
open Real (exp log HolderConjugate)
namespace ParticleReview.Growing
open Pool

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {ν : Measure W} [IsProbabilityMeasure ν]
    (D : Kernel X W) (Q : Kernel W X) [IsMarkovKernel D] [IsMarkovKernel Q]
    {z f : X → ℝ} {n j : ℕ}

abbrev SectionCell (n : ℕ) := Fin ((n+2)^2+1)

def leftEdge (i : SectionCell n) : ℝ := i.val / population n ^ 2

def rightEdge (i : SectionCell n) : ℝ := leftEdge i + (1 / population n)^2

theorem section_cell {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (n : ℕ) :
    ∃ i : SectionCell n, a ∈ Icc (leftEdge i) (rightEdge i) := by
  have hn : 0 < population n ^ 2 := by unfold population; positivity
  have h0 := mul_nonneg ha.1 hn.le
  have h : ⌊a * population n ^ 2⌋₊ ≤ (n+2)^2 := by
    refine Nat.le_of_lt_succ ((Nat.floor_lt h0).mpr ?_)
    push_cast
    have ht := mul_le_of_le_one_left hn.le ha.2
    unfold population at *
    linarith
  let i : SectionCell n := ⟨_,Nat.lt_succ_of_le h⟩
  refine ⟨i,(div_le_iff₀ hn).mpr (Nat.floor_le h0),?_⟩
  rw [rightEdge,leftEdge,div_pow,one_pow,← add_div]
  exact (le_div_iff₀ hn).mpr (Nat.lt_floor_add_one _).le

/-- The strict part of the historical recursion. Tied survivors are counted separately. -/
def maskedStep (z : X → ℝ) (a : ℝ) (f : X → ℝ) (x : X) :=
  if z x < a then sectionStep D Q z a f x else 0

omit [IsMarkovKernel Q] in
theorem measurable_maskedStep (hz : Measurable z) (a : ℝ) (hf : Measurable f) :
    Measurable (maskedStep D Q z a f) :=
  Measurable.ite (measurableSet_lt hz measurable_const)
    (measurable_sectionStep D Q hz hf a) measurable_const

theorem abs_maskedStep (hz : Measurable z) (a : ℝ) (hb : ∀ x, |f x| ≤ 1) (x : X) :
    |maskedStep D Q z a f x| ≤ 1 := by
  unfold maskedStep
  split
  · exact abs_expect_le (D x) fun w => abs_sectionMean_le (Q w) hz hb a x
  · simp

def sectionCellWeight (z : X → ℝ) (i : SectionCell n) (x : X) :=
  let g := strip z (leftEdge i) (rightEdge i)
  (g x + maskedStep D Q z (rightEdge i) g x) / 2

omit [IsMarkovKernel Q] in
theorem measurable_sectionCellWeight (hz : Measurable z) (i : SectionCell n) :
    Measurable (sectionCellWeight D Q z i) :=
  ((measurable_strip hz _ _).add
    (measurable_maskedStep D Q hz _ (measurable_strip hz _ _))).div_const _

theorem sectionCellWeight_mem (hz : Measurable z) (i : SectionCell n) (x : X) :
    sectionCellWeight D Q z i x ∈ Icc (0:ℝ) 1 := by
  obtain ⟨hl,hr⟩ := sectionStep_strip_mem D Q hz (leftEdge i) (rightEdge i) x
  simp only [sectionCellWeight,maskedStep,mem_Icc]
  split <;> unfold strip at * <;> split_ifs at * <;> constructor <;> linarith

theorem maskedStep_cell (hz : Measurable z) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    {i : SectionCell n} {a : ℝ} (ha : a ∈ Icc (leftEdge i) (rightEdge i)) (x : X) :
    |maskedStep D Q z a f x - maskedStep D Q z (leftEdge i) f x| ≤
      4 * sectionCellWeight D Q z i x := by
  have he := sectionStep_strip_le D Q hz hf hb (le_refl _) ha.1 ha.2 x
  have hp := (sectionStep_strip_mem D Q hz (leftEdge i) (rightEdge i) x).1
  by_cases hx : z x < leftEdge i
  · simp only [sectionCellWeight,maskedStep,ite_eq_left hx,ite_eq_left (hx.trans_le ha.1),
      ite_eq_left (hx.trans_le (ha.1.trans ha.2))]
    rw [show strip z (leftEdge i) (rightEdge i) x = 0 from
      ite_eq_right (fun h => hx.not_ge h.1)]
    linarith
  by_cases hy : z x < a
  · have hc := abs_maskedStep D Q hz a hb x
    simp only [sectionCellWeight,maskedStep,ite_eq_left hy,ite_eq_left (hy.trans_le ha.2),ite_eq_right hx,
      sub_zero] at hc ⊢
    rw [show strip z (leftEdge i) (rightEdge i) x = 1 from
      ite_eq_left ⟨not_lt.mp hx,hy.trans_le ha.2⟩]
    linarith
  · simp only [maskedStep,ite_eq_right hx,ite_eq_right hy,sub_self,abs_zero]
    exact mul_nonneg (by norm_num) (sectionCellWeight_mem D Q hz i x).1

variable {D Q}

theorem sectionCellWeight_integral (h : (π ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q)
    (hz : Measurable z) (hu : π.map z = unitDraw) (i : SectionCell n) :
    (∫ x, sectionCellWeight D Q z i x ∂π) ≤ (1 / population n)^2 := by
  let a := leftEdge i
  let b := rightEdge i
  have hab : a ≤ b := le_add_of_nonneg_right (sq_nonneg _)
  have hi : Integrable (strip z a b) π := .of_bound
    (measurable_strip hz a b).aestronglyMeasurable 1 (ae_of_all _ (abs_strip_le _ _ _))
  have hj : Integrable (maskedStep D Q z b (strip z a b)) π := .of_bound
    (measurable_maskedStep D Q hz b (measurable_strip hz a b)).aestronglyMeasurable 1
      (ae_of_all _ (abs_maskedStep D Q hz b (abs_strip_le _ _ _)))
  have ht : (∫ x, maskedStep D Q z b (strip z a b) x ∂π) ≤ b-a := by
    have hx := sectionStep_strip_integral h hz hu hab
    rw [← integral_indicator (measurableSet_lt hz measurable_const)] at hx
    exact hx
  simp only [sectionCellWeight]
  rw [integral_div,integral_add hi hj]
  have hw : b-a = (1 / population n)^2 := add_sub_cancel_left _ _
  linarith [strip_uniform hz hu hab]

/-- Every cell and every historical shell are controlled on the same row. -/
def MeshGood (D : Kernel X W) (Q : Kernel W X) (z : X → ℝ)
    (t : Slice.Past X n j) (B : ℝ) : Prop :=
  (∀ i : SectionCell n, recordSum z (sectionCellWeight D Q z i) t ≤ B) ∧
  ∀ a : ℝ, recordSum z ({x | z x = a}.indicator 1) t ≤ B

variable (μ : Measure Ω) [IsProbabilityMeasure μ] {F : ℝ → X → Ω → X}

theorem mesh_confidence (h : (π ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q)
    (hz : Measurable z) (hu : π.map z = unitDraw)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    (hl : BirthBound μ D Q z F) (n k : ℕ) (t : ℝ) :
    (directLaw π μ n).real {ζ | ∃ j ≤ k,
      ¬ MeshGood D Q z (Slice.past z F j ζ) (sectionBudget n k t)} ≤ 2 * exp (-t) := by
  have hn : 0 < population n := by unfold population; positivity
  have he := historical_family_confidence μ h HolderConjugate.two_two hz hF hl n k
    (fun i : SectionCell n => sectionCellWeight D Q z i) (measurable_sectionCellWeight D Q hz)
    (fun i x => (sectionCellWeight_mem D Q hz i x).1) (fun i x => (sectionCellWeight_mem D Q hz i x).2)
    (show 0 ≤ 1 / population n by positivity)
    (fun i => by rw [Real.rpow_two]; exact sectionCellWeight_integral h hz hu i) t
  rw [show 2 * population n * (1 / population n) = 2 by field_simp,
    show (Fintype.card (SectionCell n) : ℝ) = population n ^ 2 + 1 by
      simp [SectionCell,population]] at he
  have hs := historical_shell_confidence μ h hz hu hF hl n k t
  rw [two_mul]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans (add_le_add he hs))
  rintro ζ ⟨j,hjk,hbad⟩
  by_contra hno
  exact hbad ⟨fun i => le_of_not_ge fun h' => hno (.inl ⟨j,hjk,i,h'⟩),
    fun a => le_of_not_ge fun h' => hno (.inr ⟨j,hjk,a,h'⟩)⟩

end ParticleReview.Growing
