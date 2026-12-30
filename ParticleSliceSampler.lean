module

public import ParticlePoolGibbs
public import ParticleConullDraw

/-! # An exact slice draw from one uniform

The exact strict-cut redraw holds the seed at a null cut and otherwise
draws from the prior conditioned on the strict cut. It is a jointly
measurable Markov kernel in the cut and the seed on any measurable
space, and on a standard Borel space one measurable function of the
cut, the seed and one uniform implements it at every cut and seed. No
uniform rank law is assumed for the score. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
open scoped ProbabilityTheory
namespace ParticleReview.Slice

variable {X : Type} [MeasurableSpace X]

/-- The exact redraw below the strict cut `a`. A null cut holds the seed. -/
def exact (π : Measure X) (z : X → ℝ) (a : ℝ) (x : X) : Measure X :=
  if π {y | z y < a} = 0 then Measure.dirac x else π[|{y | z y < a}]

theorem exact_null {π : Measure X} {z : X → ℝ} {a : ℝ} (h : π {y | z y < a} = 0) (x : X) :
    exact π z a x = Measure.dirac x := ite_eq_left h

theorem exact_pos {π : Measure X} {z : X → ℝ} {a : ℝ} (h : π {y | z y < a} ≠ 0) (x : X) :
    exact π z a x = π[|{y | z y < a}] := ite_eq_right h

instance isProbabilityMeasure_exact (π : Measure X) [IsProbabilityMeasure π] (z : X → ℝ)
    (a : ℝ) (x : X) : IsProbabilityMeasure (exact π z a x) := by
  by_cases h : π {y | z y < a} = 0
  · rw [exact_null h]
    infer_instance
  · rw [exact_pos h]
    exact cond_isProbabilityMeasure h

/-- The value on a measurable set, in a form measurable in the cut and the seed. -/
theorem exact_apply (π : Measure X) {z : X → ℝ} (hz : Measurable z) (a : ℝ) (x : X)
    {B : Set X} (hB : MeasurableSet B) :
    exact π z a x B = if π {y | z y < a} = 0 then B.indicator (1 : X → ENNReal) x
      else (π {y | z y < a})⁻¹ * π ({y | z y < a} ∩ B) := by
  by_cases h : π {y | z y < a} = 0
  · rw [exact_null h, ite_eq_left h, Measure.dirac_apply' _ hB]
  · rw [exact_pos h, ite_eq_right h, cond_apply (measurableSet_lt hz measurable_const)]

/-- The exact redraw as a kernel in the cut and the seed, including null cuts. -/
def kernel (π : Measure X) [IsProbabilityMeasure π] {z : X → ℝ} (hz : Measurable z) :
    Kernel (ℝ × X) X where
  toFun t := exact π z t.1 t.2
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    have hS : MeasurableSet {p : ℝ × X | z p.2 < p.1} :=
      measurableSet_lt (hz.comp measurable_snd) measurable_fst
    have hm : Measurable fun a : ℝ => π {y | z y < a} := measurable_measure_prodMk_left hS
    have hmB : Measurable fun a : ℝ => π ({y | z y < a} ∩ B) :=
      measurable_measure_prodMk_left (hS.inter (measurable_snd hB))
    simp_rw [exact_apply π hz _ _ hB]
    exact Measurable.ite ((hm.comp measurable_fst) (measurableSet_singleton 0))
      ((measurable_one.indicator hB).comp measurable_snd)
      ((hm.comp measurable_fst).inv.mul (hmB.comp measurable_fst))

instance (π : Measure X) [IsProbabilityMeasure π] {z : X → ℝ} (hz : Measurable z) :
    IsMarkovKernel (kernel π hz) :=
  ⟨fun t => isProbabilityMeasure_exact π z t.1 t.2⟩

theorem kernel_apply (π : Measure X) [IsProbabilityMeasure π] {z : X → ℝ} (hz : Measurable z)
    (a : ℝ) (x : X) : kernel π hz (a,x) = exact π z a x := rfl

/-- One jointly measurable function of the cut, the seed and one uniform has
the exact strict-cut redraw law at every cut and every seed. -/
theorem sampler [StandardBorelSpace X] (π : Measure X) [IsProbabilityMeasure π] {z : X → ℝ}
    (hz : Measurable z) :
    ∃ F : ℝ → X → ℝ → X, Measurable (fun t : ℝ × X × ℝ => F t.1 t.2.1 t.2.2) ∧
      ∀ a x, unitDraw.map (F a x) = exact π z a x := by
  let := nonempty_of_isProbabilityMeasure π
  obtain ⟨f,hf,hl⟩ := Conull.uniform_draw (kernel π hz)
  exact ⟨fun a x u => f (a,x) u,
    hf.comp ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd),
    fun a x => hl (a,x)⟩

end ParticleReview.Slice
