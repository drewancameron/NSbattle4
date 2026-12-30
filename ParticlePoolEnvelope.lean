module

public import Challenge
public import ParticlePoolConditional

/-! # A positive bound for ordered conditional pools

Each attempt may use its own auxiliary kernels and pool size. The
majorant omits all cuts and has a computable prior integral. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace ParticleReview.Pool

variable {X W : Type} [MeasurableSpace X] [MeasurableSpace W]
  {ι : Type*} (D : ι → Kernel X W) (Q : ι → Kernel W X)
  [∀ i, IsMarkovKernel (D i)] [∀ i, IsMarkovKernel (Q i)]
  (m : ι → ℕ) {z f : X → ℝ} {B : ℝ}

def ordered (z : X → ℝ) (a : ℝ) (f : X → ℝ) : List ι → X → ℝ
  | [] => f
  | j :: l => step (D j) (Q j) (m j) z a (ordered z a f l)

def envelope (f : X → ℝ) : List ι → X → ℝ
  | [] => f
  | j :: l => fun x => envelope f l x + m j * redraw (D j) (Q j) (envelope f l) x

def factor : List ι → ℝ
  | [] => 1
  | j :: l => (1 + (m j : ℝ)) * factor l

theorem ordered_properties (hz : Measurable z) (hf : Measurable f)
    (hn : 0 ≤ f) (hb : ∀ x, |f x| ≤ B) (a : ℝ) (l : List ι) :
    Measurable (ordered D Q m z a f l) ∧ 0 ≤ ordered D Q m z a f l ∧
      ∀ x, |ordered D Q m z a f l x| ≤ B := by
  induction l with
  | nil => exact ⟨hf, hn, hb⟩
  | cons j l ih =>
    exact ⟨(measurable_step (D j) (Q j) (m j) hz ih.1 ih.2.2).comp
      ((measurable_const (a := a)).prodMk measurable_id), step_nonneg _ _ _ z a ih.2.1,
      abs_step_le _ _ _ z a ih.2.2⟩

theorem envelope_properties (hf : Measurable f) (hn : 0 ≤ f) (hb : ∀ x, |f x| ≤ B)
    (l : List ι) :
    Measurable (envelope D Q m f l) ∧ 0 ≤ envelope D Q m f l ∧
      ∀ x, |envelope D Q m f l x| ≤ factor m l * B := by
  induction l with
  | nil => simpa only [envelope, factor, one_mul] using And.intro hf (And.intro hn hb)
  | cons j l ih =>
    refine ⟨ih.1.add (measurable_const.mul (measurable_redraw (D j) (Q j) ih.1)),
      fun x => add_nonneg (ih.2.1 x) (mul_nonneg (Nat.cast_nonneg _)
        (integral_nonneg fun w => integral_nonneg ih.2.1)), fun x => ?_⟩
    rw [factor, mul_assoc, add_mul, one_mul, envelope]
    refine (abs_add_le _ _).trans (add_le_add (ih.2.2 x) ?_)
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (abs_redraw_le _ _ ih.2.2 x) (Nat.cast_nonneg _)

private theorem redraw_mono_nn {g : X → ℝ} (j : ι) (hn : 0 ≤ f) (hg : Measurable g)
    (hb : ∀ x, |g x| ≤ B) (h : f ≤ g) (x : X) :
    redraw (D j) (Q j) f x ≤ redraw (D j) (Q j) g x := by
  have hi : Integrable (fun w => ∫ y, g y ∂Q j w) (D j x) :=
    .of_bound hg.stronglyMeasurable.integral_kernel.aestronglyMeasurable B
      (ae_of_all _ fun w => abs_expect_le (Q j w) hb)
  exact integral_mono_of_nonneg (ae_of_all _ fun w => integral_nonneg hn) hi
    (ae_of_all _ fun w => integral_mono_of_nonneg (ae_of_all _ hn)
      (.of_bound hg.aestronglyMeasurable B (ae_of_all _ hb)) (ae_of_all _ h))

theorem ordered_le (hz : Measurable z) (hf : Measurable f)
    (hn : 0 ≤ f) (hb : ∀ x, |f x| ≤ B) (a : ℝ) (l : List ι) :
    ordered D Q m z a f l ≤ envelope D Q m f l := by
  induction l with
  | nil => exact le_rfl
  | cons j l ih =>
    obtain ⟨hg, hp, hu⟩ := ordered_properties D Q m hz hf hn hb a l
    obtain ⟨hG, _, hU⟩ := envelope_properties D Q m hf hn hb l
    exact fun x => (step_le (D j) (Q j) (m j) hz hg hu hp a x).trans
      (add_le_add (ih x) (mul_le_mul_of_nonneg_left
        (redraw_mono_nn D Q j hp hG hU ih x) (Nat.cast_nonneg _)))

theorem envelope_integral {π : Measure X} [IsProbabilityMeasure π]
    {ν : ι → Measure W} [∀ i, IsProbabilityMeasure (ν i)]
    (h : ∀ i, (π ⊗ₘ D i).map Prod.swap = ν i ⊗ₘ Q i)
    (hf : Measurable f) (hn : 0 ≤ f) (hb : ∀ x, |f x| ≤ B) (l : List ι) :
    (∫ x, envelope D Q m f l x ∂π) = factor m l * ∫ x, f x ∂π := by
  induction l with
  | nil => simp [envelope, factor]
  | cons j l ih =>
    obtain ⟨hg, _, hu⟩ := envelope_properties D Q m hf hn hb l
    have hi : Integrable (envelope D Q m f l) π :=
      .of_bound hg.aestronglyMeasurable _ (ae_of_all _ hu)
    have hj : Integrable (redraw (D j) (Q j) (envelope D Q m f l)) π :=
      .of_bound (measurable_redraw _ _ hg).aestronglyMeasurable _
        (ae_of_all _ (abs_redraw_le _ _ hu))
    simp only [envelope, factor]
    rw [integral_add hi (hj.const_mul _), integral_const_mul, redraw_invariant (h j) hg hu, ih,
      mul_assoc, add_mul, one_mul]

section
variable {π : Measure X} {ν : Measure W} [IsProbabilityMeasure π] [IsProbabilityMeasure ν]
    {U : Kernel X W} {V : Kernel W X} [IsMarkovKernel U] [IsMarkovKernel V]
    {a b : ℝ}

omit [IsProbabilityMeasure π] in
theorem strip_uniform (hz : Measurable z) (hu : π.map z = NestedSampling.unitDraw)
    (hab : a ≤ b) : (∫ x, strip z a b x ∂π) ≤ b - a := by
  have he : (∫ x, strip z a b x ∂π) = π.real (z ⁻¹' Set.Ico a b) :=
    by simpa [strip, Set.indicator, Set.mem_Ico] using
        integral_indicator_one (μ := π) (hz (measurableSet_Ico (a := a) (b := b)))
  rw [he, Measure.real, ← Measure.map_apply hz measurableSet_Ico, hu]
  exact (ENNReal.toReal_mono (by simp [Real.volume_Ico])
    (Measure.restrict_le_self (μ := volume) (s := Set.Ioo (0:ℝ) 1) (Set.Ico a b))).trans_eq
    (by simp [Real.volume_Ico, hab])

theorem integrated_strip_uniform (k : ℕ) (h : (π ⊗ₘ U).map Prod.swap = ν ⊗ₘ V)
    (hz : Measurable z) (hu : π.map z = NestedSampling.unitDraw)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) (hab : a ≤ b) :
    (∫ x, |step U V k z b f x - step U V k z a f x| ∂π) ≤
      2 * B * k * (b - a) := by
  apply (integrated_strip k h hz hf hb hab).trans
  let := nonempty_of_isProbabilityMeasure π
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb (Classical.arbitrary X))
  exact mul_le_mul_of_nonneg_left (strip_uniform hz hu hab) (by positivity)

end
end ParticleReview.Pool
