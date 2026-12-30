module

public import ParticleSectionPrimitiveScale
public import ParticleSectionResponseData

/-! # The deterministic curve of birth tests

The bounded solution is unique on the integration interval. Extending
the curve constantly at both endpoints gives a global Lipschitz bound.
Neither the draw implementation nor the population enters this curve.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set Filter Topology
open Real (exp sqrt)
namespace ParticleReview.Growing
open Pool Location

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z f : X → ℝ} {F : ℝ → X → Ω → X} {B : ℝ → X → ℝ} {H K s : ℝ} {n j : ℕ}

/-- Select a bounded solution when one exists. Only its restriction to
the interval is used, and all solutions agree there. -/
def sectionIntegrand (D : Kernel X W) (Q : Kernel W X) [IsMarkovKernel D] [IsMarkovKernel Q]
    (z f : X → ℝ) (H : ℝ) :=
  Classical.epsilon (fun B => ∃ K, SectionVolterra D Q z f B H K)

theorem sectionIntegrand_spec (D : Kernel X W) (Q : Kernel W X)
    [IsMarkovKernel D] [IsMarkovKernel Q] (hz : Measurable z) (hH : 0 ≤ H)
    (hf : Measurable f) (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    ∃ K, SectionVolterra D Q z f (sectionIntegrand D Q z f H) H K := by
  obtain ⟨C,hC⟩ := hb
  obtain ⟨B,hB⟩ := section_volterra D Q hz hH hf (le_max_right C 0)
    (fun x => (hC x).trans (le_max_left _ _))
  exact Classical.epsilon_spec (p := fun B => ∃ K, SectionVolterra D Q z f B H K) ⟨B,_,hB⟩

def sectionClamp (H t : ℝ) := min (max t 0) H

private theorem sectionClamp_mem (hH : 0 ≤ H) (t : ℝ) : sectionClamp H t ∈ Icc 0 H :=
  ⟨le_min (le_max_right _ _) hH,min_le_right _ _⟩

private theorem sectionClamp_gap (H s t : ℝ) : |sectionClamp H s - sectionClamp H t| ≤ |s-t| :=
  (abs_min_sub_min_le_max _ _ _ _).trans (max_le (abs_max_sub_max_le_abs ..)
    (by rw [sub_self,abs_zero]; exact abs_nonneg _))

def sectionBackwardTest (f : X → ℝ) (B : ℝ → X → ℝ) (H t : ℝ) (x : X) :=
  let s := sectionClamp H t
  exp (-s) * f x + sectionPrimitive B H s x

/-- The corrected test, extended by constants outside the horizon. -/
def sectionBackwardCurve (D : Kernel X W) (Q : Kernel W X)
    [IsMarkovKernel D] [IsMarkovKernel Q] (z f : X → ℝ) (H : ℝ) :=
  sectionBackwardTest f (sectionIntegrand D Q z f H) H

/-- The original-scale variance. The initial cloud contributes the first term. -/
def sectionResponseVariance (π : Measure X) (D : Kernel X W) (Q : Kernel W X)
    [IsMarkovKernel D] [IsMarkovKernel Q] (z f : X → ℝ) (H : ℝ) :=
  let G := sectionBackwardCurve D Q z f H
  variance (G 0) π + curveVariance π z H G

theorem SectionVolterra.curve_eq (V : SectionVolterra D Q z f B H K)
    (hz : Measurable z) (hs : s ∈ Icc 0 H) (x : X) :
    sectionBackwardCurve D Q z f H s x = exp (-s) * f x + sectionPrimitive B H s x := by
  have h : ∃ k, SectionVolterra D Q z f (sectionIntegrand D Q z f H) H k :=
    Classical.epsilon_spec (p := fun B => ∃ k, SectionVolterra D Q z f B H k) ⟨B,_,V⟩
  obtain ⟨k,hk⟩ := h
  have he : sectionClamp H s = s := (congrArg (fun v => min v H) (max_eq_left hs.1)).trans
    (min_eq_left hs.2)
  simp only [sectionBackwardCurve,sectionBackwardTest,he,hk.primitive_eq hz V hs]

private theorem sectionBackwardTest_lipschitz (E : SectionEquation D Q z f B H K)
    (s t : ℝ) (x : X) :
    |sectionBackwardTest f B H s x - sectionBackwardTest f B H t x| ≤ (1+K) * |s-t| := by
  let a := sectionClamp H s
  let b := sectionClamp H t
  have he : |exp (-a) * f x - exp (-b) * f x| ≤ |a-b| := by
    rw [← sub_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (E.unit _)).trans
      (response_exp (sectionClamp_mem E.horizon s).1 (sectionClamp_mem E.horizon t).1)
  unfold sectionBackwardTest
  dsimp only
  rw [add_sub_add_comm]
  have hk := E.nonneg
  exact (abs_add_le ..).trans ((add_le_add he
    (sectionPrimitive_lipschitz E.measurable E.bound H a b x)).trans
    ((le_of_eq (by ring : |a-b| + K * |a-b| = (1+K) * |a-b|)).trans
      (mul_le_mul_of_nonneg_left (sectionClamp_gap H s t) (by positivity))))

theorem section_scaled_curve (D : Kernel X W) (Q : Kernel W X)
    [IsMarkovKernel D] [IsMarkovKernel Q] (hz : Measurable z) (hH : 0 ≤ H)
    (hf : Measurable f) (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    ∃ (c : ℝ) (B : ℝ → X → ℝ) (K : ℝ) (G : ℝ → X → ℝ), 0 < c ∧
      SectionEquation D Q z (fun x => f x / c) B H K ∧
      (∀ s ∈ Icc 0 H, ∀ x, G s x = exp (-s) * (f x / c) + sectionPrimitive B H s x) ∧
      (∀ t, Measurable (G t)) ∧ (∀ t x, |G t x| ≤ 1) ∧
      (∀ s t x, |G s x - G t x| ≤ (1+K) * |s-t|) ∧
      sectionBackwardCurve D Q z f H = (fun t x => c * G t x) := by
  obtain ⟨C,hC⟩ := hb
  obtain ⟨c,hc,hu,B,K,hK,hm,bb,_,hp,hg,he⟩ :=
    section_primitive_scaled D Q hz hH hf (le_max_right C 0)
      (fun x => (hC x).trans (le_max_left _ _))
  let g (x) := f x / c
  have V : SectionVolterra D Q z g B H K := ⟨hK,hm,bb,he⟩
  have E : SectionEquation D Q z g B H K := ⟨V,hH,hf.div_const c,hu,hp⟩
  refine ⟨c,B,K,sectionBackwardTest g B H,hc,E,?_,?_,fun t x => hg _ (sectionClamp_mem hH t) x,
    sectionBackwardTest_lipschitz E,?_⟩
  · intro s hs x
    simp only [sectionBackwardTest,sectionClamp,max_eq_left hs.1,min_eq_left hs.2,g]
  · exact fun t => (E.mark.const_mul _).add
      (measurable_sectionPrimitive hm H).of_uncurry_left
  · have V' := V.const_mul c
    have hid : (fun x => c * g x) = f := funext fun x => mul_div_cancel₀ _ hc.ne'
    rw [hid] at V'
    obtain ⟨k,hk⟩ := sectionIntegrand_spec D Q hz hH hf ⟨C,hC⟩
    funext t x
    simp only [sectionBackwardCurve,sectionBackwardTest,hk.primitive_eq hz V' (sectionClamp_mem hH t),
      sectionPrimitive_const_mul,mul_add,mul_left_comm c (exp _),g,mul_div_cancel₀ _ hc.ne']

end ParticleReview.Growing
