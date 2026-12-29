module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Joint convergence in distribution from products of strict lower tails

`fine_joint` is a generic planar criterion. Two real random variables on
row-dependent probability spaces converge jointly in distribution to the
product law `ν.prod ρ` as soon as every joint strict lower tail
`P(X_n < a, Y_n < b)` converges to `ν (Iio a) * ρ (Iio b)`.

No continuity of the limiting marginals is assumed. The hypothesis holds at
every pair of real levels, including atoms of `ν` and `ρ`. The half-open
rectangles `Ico a b ×ˢ Ico c d` form a π-system containing arbitrarily small
neighbourhoods of each point. Each rectangle probability is a signed sum of
four joint lower tails. The conclusion follows from
`IsPiSystem.tendsto_probabilityMeasure_of_tendsto_of_mem`. -/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace ParticleReview.Shrinking

/-- The joint strict lower tail event of a pair of real functions. -/
private def fineTail {Ω : Type*} (X Y : Ω → ℝ) (a b : ℝ) : Set Ω :=
  {ω | X ω < a ∧ Y ω < b}

private lemma measurableSet_fineTail {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (a b : ℝ) :
    MeasurableSet (fineTail X Y a b) :=
  (measurableSet_lt hX measurable_const).inter (measurableSet_lt hY measurable_const)

/-- The half-open rectangles of the plane. -/
private def fineRectangles : Set (Set (ℝ × ℝ)) :=
  {t | ∃ a b c d : ℝ, t = Ico a b ×ˢ Ico c d}

private lemma isPiSystem_fineRectangles : IsPiSystem fineRectangles := by
  rintro - ⟨a, b, c, d, rfl⟩ - ⟨a', b', c', d', rfl⟩ -
  exact ⟨max a a', min b b', max c c', min d d', by
    rw [prod_inter_prod, Ico_inter_Ico, Ico_inter_Ico]⟩

private lemma measurableSet_of_mem_fineRectangles {s : Set (ℝ × ℝ)} (hs : s ∈ fineRectangles) :
    MeasurableSet s := by
  obtain ⟨a, b, c, d, rfl⟩ := hs
  exact measurableSet_Ico.prod measurableSet_Ico

/-- Every open set of the plane contains a half-open rectangle which is a
neighbourhood of any prescribed point of it. -/
private lemma exists_fineRectangle_nhds (u : Set (ℝ × ℝ)) (hu : IsOpen u) (x : ℝ × ℝ) (hx : x ∈ u) :
    ∃ s ∈ fineRectangles, s ∈ 𝓝 x ∧ s ⊆ u := by
  obtain ⟨ε, εpos, hε⟩ : ∃ ε > 0, Metric.ball x ε ⊆ u := Metric.isOpen_iff.1 hu x hx
  refine ⟨Ico (x.1 - ε / 2) (x.1 + ε / 2) ×ˢ Ico (x.2 - ε / 2) (x.2 + ε / 2),
    ⟨_, _, _, _, rfl⟩, ?_, ?_⟩
  · refine prod_mem_nhds ?_ ?_
    · exact Ico_mem_nhds (by linarith) (by linarith)
    · exact Ico_mem_nhds (by linarith) (by linarith)
  · rintro ⟨y₁, y₂⟩ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    apply hε
    simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sup_lt_iff, abs_lt] at *
    constructor <;> constructor <;> linarith

/-- The probability of a half-open rectangle event as a signed sum of four
joint strict lower tails. -/
private lemma fineTail_rectangle {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) :
    μ.real {ω | (X ω, Y ω) ∈ Ico a b ×ˢ Ico c d} =
      μ.real (fineTail X Y b d) - μ.real (fineTail X Y a d)
        - μ.real (fineTail X Y b c) + μ.real (fineTail X Y a c) := by
  set E : Set Ω := {ω | (X ω, Y ω) ∈ Ico a b ×ˢ Ico c d} with hE
  have hEm : MeasurableSet E :=
    (measurableSet_Ico.prod measurableSet_Ico).preimage (hX.prodMk hY)
  have hUm : MeasurableSet (fineTail X Y a d ∪ fineTail X Y b c) :=
    (measurableSet_fineTail hX hY a d).union (measurableSet_fineTail hX hY b c)
  have hsplit : fineTail X Y b d = E ∪ (fineTail X Y a d ∪ fineTail X Y b c) := by
    ext ω
    simp only [fineTail, hE, mem_ofPred_eq, mem_union, mem_prod, mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h3 : a ≤ X ω
      · by_cases h4 : c ≤ Y ω
        · exact Or.inl ⟨⟨h3, h1⟩, h4, h2⟩
        · exact Or.inr (Or.inr ⟨h1, not_le.1 h4⟩)
      · exact Or.inr (Or.inl ⟨not_le.1 h3, h2⟩)
    · rintro (⟨⟨-, h1⟩, -, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2⟩
      · exact ⟨h1.trans_le hab, h2⟩
      · exact ⟨h1, h2.trans_le hcd⟩
  have hdisj : Disjoint E (fineTail X Y a d ∪ fineTail X Y b c) := by
    rw [Set.disjoint_left]
    intro ω hω hω'
    simp only [hE, mem_ofPred_eq, mem_prod, mem_Ico] at hω
    simp only [fineTail, mem_union, mem_ofPred_eq] at hω'
    rcases hω' with h | h
    · exact absurd h.1 (not_lt.2 hω.1.1)
    · exact absurd h.2 (not_lt.2 hω.2.1)
  have hinter : fineTail X Y a d ∩ fineTail X Y b c = fineTail X Y a c := by
    ext ω
    simp only [fineTail, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h1, -⟩, -, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, h2.trans_le hcd⟩, h1.trans_le hab, h2⟩
  have h1 : μ.real (fineTail X Y b d) =
      μ.real E + μ.real (fineTail X Y a d ∪ fineTail X Y b c) := by
    rw [hsplit]
    exact measureReal_union hdisj hUm
  have h2 : μ.real (fineTail X Y a d ∪ fineTail X Y b c) + μ.real (fineTail X Y a c) =
      μ.real (fineTail X Y a d) + μ.real (fineTail X Y b c) := by
    rw [← hinter]
    exact measureReal_union_add_inter (measurableSet_fineTail hX hY b c)
  linarith

/-- The mass of a half-open interval as a difference of strict lower tails. -/
private lemma real_Ico_eq_sub (ν : Measure ℝ) [IsFiniteMeasure ν] {a b : ℝ} (hab : a ≤ b) :
    ν.real (Ico a b) = ν.real (Iio b) - ν.real (Iio a) := by
  have h : Iio b \ Iio a = Ico a b := by
    ext x
    simp only [Set.mem_sdiff, mem_Iio, not_lt, mem_Ico]
    tauto
  rw [← h]
  exact measureReal_sdiff (Iio_subset_Iio hab) measurableSet_Iio

/-- **Joint convergence from product lower tails.** If every joint strict
lower tail of `(X n, Y n)` converges to the product of the strict lower tails
of two probability laws `ν` and `ρ`, at every pair of real levels, then
`(X n, Y n)` converges in distribution to `ν.prod ρ`. -/
theorem fine_joint {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X Y : ∀ n, Ω n → ℝ) (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    (ν ρ : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (h : ∀ a b : ℝ, Tendsto (fun n => (μ n).real {ω | X n ω < a ∧ Y n ω < b}) atTop
      (𝓝 (ν.real (Iio a) * ρ.real (Iio b)))) :
    TendstoInDistribution (fun n ω => (X n ω, Y n ω)) atTop id μ (ν.prod ρ) := by
  have hXY : ∀ n, Measurable (fun ω => (X n ω, Y n ω)) := fun n => (hX n).prodMk (hY n)
  refine ⟨fun n => (hXY n).aemeasurable, aemeasurable_id, ?_⟩
  apply isPiSystem_fineRectangles.tendsto_probabilityMeasure_of_tendsto_of_mem
    (fun s hs => measurableSet_of_mem_fineRectangles hs) exists_fineRectangle_nhds
  rintro s ⟨a, b, c, d, rfl⟩
  rw [← NNReal.tendsto_coe]
  have hcoe : ∀ (m : Measure (ℝ × ℝ)) (hm : IsProbabilityMeasure m) (S : Set (ℝ × ℝ)),
      ((DFunLike.coe (F := ProbabilityMeasure (ℝ × ℝ)) ⟨m, hm⟩ S : NNReal) : ℝ) = m.real S := by
    intro m hm S
    rw [ProbabilityMeasure.mk_apply]
    rfl
  have hrow : ∀ n, ((μ n).map (fun ω => (X n ω, Y n ω))).real (Ico a b ×ˢ Ico c d) =
      (μ n).real {ω | (X n ω, Y n ω) ∈ Ico a b ×ˢ Ico c d} := by
    intro n
    rw [map_measureReal_apply (hXY n) (measurableSet_Ico.prod measurableSet_Ico)]
    rfl
  have hlim : ((ν.prod ρ).map id).real (Ico a b ×ˢ Ico c d) =
      ν.real (Ico a b) * ρ.real (Ico c d) := by
    rw [Measure.map_id, measureReal_prod_prod]
  simp only [hcoe, hrow, hlim]
  rcases lt_or_ge b a with hba | hab
  · simp [Ico_eq_empty (not_lt.2 hba.le)]
  rcases lt_or_ge d c with hdc | hcd
  · simp [Ico_eq_empty (not_lt.2 hdc.le)]
  have hfun : (fun n => (μ n).real {ω | (X n ω, Y n ω) ∈ Ico a b ×ˢ Ico c d}) =
      fun n => (μ n).real (fineTail (X n) (Y n) b d) - (μ n).real (fineTail (X n) (Y n) a d)
        - (μ n).real (fineTail (X n) (Y n) b c) + (μ n).real (fineTail (X n) (Y n) a c) :=
    funext fun n => fineTail_rectangle (μ n) (hX n) (hY n) hab hcd
  have hval : ν.real (Ico a b) * ρ.real (Ico c d) =
      ν.real (Iio b) * ρ.real (Iio d) - ν.real (Iio a) * ρ.real (Iio d)
        - ν.real (Iio b) * ρ.real (Iio c) + ν.real (Iio a) * ρ.real (Iio c) := by
    rw [real_Ico_eq_sub ν hab, real_Ico_eq_sub ρ hcd]
    ring
  rw [hfun, hval]
  exact (((h b d).sub (h a d)).sub (h b c)).add (h a c)

end ParticleReview.Shrinking
