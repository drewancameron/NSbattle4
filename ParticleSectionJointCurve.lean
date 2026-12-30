module

public import ParticleSectionResponse

/-! # Linearity of the deterministic backward curve

A finite sum of solutions solves the equation for the sum of marks.
Uniqueness identifies the resulting primitive with the sum of the
individual primitives throughout the interval of integration.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace ParticleReview.Growing
open Pool

variable {X W : Type} [MeasurableSpace X] [MeasurableSpace W]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z : X → ℝ} {H : ℝ} {p : ℕ} {f : Fin p → X → ℝ}
    {B : Fin p → ℝ → X → ℝ} {K : Fin p → ℝ}

private theorem maskedStep_sum (D : Kernel X W) (Q : Kernel W X)
    [IsMarkovKernel D] [IsMarkovKernel Q] (hz : Measurable z)
    (hf : ∀ i, Measurable (f i)) (bf : ∀ i, ∃ C : ℝ, ∀ x, |f i x| ≤ C) (r : ℝ) (x : X) :
    maskedStep D Q z r (fun y => ∑ i, f i y) x = ∑ i, maskedStep D Q z r (f i) x := by
  by_cases hx : z x < r
  · choose C hC using bf
    have hi (i : Fin p) : Integrable (fun w => sectionMean (Q w) z r (f i) x) (D x) :=
      .of_bound ((measurable_sectionMean Q hz (hf i) r).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable (C i)
        (ae_of_all _ fun w => abs_sectionMean_le (Q w) hz (hC i) r x)
    simp only [maskedStep,ite_eq_left hx,sectionStep]
    rw [← integral_finsetSum _ fun i _ => hi i]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    have hj (i : Fin p) : Integrable (fun y => if z y < r then f i y else 0) (Q w) :=
      (Integrable.of_bound (hf i).aestronglyMeasurable (C i) (ae_of_all (Q w) (hC i))).indicator
        (measurableSet_lt hz measurable_const)
    by_cases hw : mass (Q w) z r = 0
    · simp only [sectionMean,ite_eq_left hw]
    simp only [sectionMean,ite_eq_right hw]
    rw [← Finset.sum_div,← integral_finsetSum _ fun i _ => hj i]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    by_cases hy : z y < r <;> simp [hy]
  · simp [maskedStep,hx]

private theorem sectionPrimitive_sum (V : ∀ i, SectionVolterra D Q z (f i) (B i) H (K i))
    (s : ℝ) (x : X) :
    sectionPrimitive (fun t y => ∑ i, B i t y) H s x = ∑ i, sectionPrimitive (B i) H s x :=
  intervalIntegral.integral_finsetSum fun i _ =>
    sectionPrimitive_integrable (V i).measurable (V i).bound s H x

theorem SectionVolterra.sum (V : ∀ i, SectionVolterra D Q z (f i) (B i) H (K i))
    (hz : Measurable z) (hf : ∀ i, Measurable (f i))
    (bf : ∀ i, ∃ C : ℝ, ∀ x, |f i x| ≤ C) :
    SectionVolterra D Q z (fun y => ∑ i, f i y) (fun t y => ∑ i, B i t y) H (∑ i, K i) := by
  refine ⟨Finset.sum_nonneg (fun i _ => (V i).nonneg),
    Finset.measurable_fun_sum _ (fun i _ => (V i).measurable),
    fun t y => (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ =>
      (V i).bound t y),?_⟩
  intro s hs x
  have hp (i) : Measurable (sectionPrimitive (B i) H s) :=
    (measurable_sectionPrimitive (V i).measurable H).of_uncurry_left
  have bp (i) : ∃ C : ℝ, ∀ x, |sectionPrimitive (B i) H s x| ≤ C :=
    ⟨_,abs_sectionPrimitive (V i).bound H s⟩
  have he : (if z x < Real.exp (-s) then ∑ i, f i x else 0) =
      ∑ i, if z x < Real.exp (-s) then f i x else 0 := by
    by_cases h : z x < Real.exp (-s) <;> simp [h]
  rw [funext (sectionPrimitive_sum V s),maskedStep_sum D Q hz hf bf,maskedStep_sum D Q hz hp bp,
    he,← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => (V i).equation s hs x

/-- The backward test for a linear combination uses precisely the same
coefficients at the initial cloud and at every completed birth. -/
theorem sectionBackwardCurve_sum (D : Kernel X W) (Q : Kernel W X)
    [IsMarkovKernel D] [IsMarkovKernel Q] {z : X → ℝ} {H : ℝ}
    (hz : Measurable z) (hH : 0 ≤ H) {p : ℕ} {f : Fin p → X → ℝ}
    (hf : ∀ i, Measurable (f i)) (bf : ∀ i, ∃ C : ℝ, ∀ x, |f i x| ≤ C) (a : Fin p → ℝ)
    {s : ℝ} (hs : s ∈ Icc 0 H) (x : X) :
    sectionBackwardCurve D Q z (fun y => ∑ i, a i * f i y) H s x =
      ∑ i, a i * sectionBackwardCurve D Q z (f i) H s x := by
  choose K V using fun i => sectionIntegrand_spec D Q hz hH (hf i) (bf i)
  have hg (i) : Measurable (fun y => a i * f i y) := (hf i).const_mul _
  have bg (i) : ∃ C : ℝ, ∀ x, |a i * f i x| ≤ C := by
    obtain ⟨C,hC⟩ := bf i
    refine ⟨|a i| * C,fun y => ?_⟩
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hC y) (abs_nonneg _)
  let scaled i := (V i).const_mul (a i)
  have S := SectionVolterra.sum scaled hz hg bg
  rw [S.curve_eq hz hs x,sectionPrimitive_sum scaled,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(V i).curve_eq hz hs x,sectionPrimitive_const_mul,mul_add,mul_left_comm]

end ParticleReview.Growing
