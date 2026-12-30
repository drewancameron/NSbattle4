module

public import ParticleSectionPrimitive
import all ParticleSectionPrimitivePicard
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Uniqueness and scaling for the deterministic section response

On the prescribed time interval any two bounded solutions agree
pointwise. Their extensions outside the interval may differ. Scaling a
solution scales both the forcing and the integrated mark.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace ParticleReview.Growing
open Pool

variable {X W : Type} [MeasurableSpace X] [MeasurableSpace W]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z f : X → ℝ} {H K K' C : ℝ} {B B' : ℝ → X → ℝ}

/-- A bounded integrand for the backward equation before normalisation. -/
structure SectionVolterra (D : Kernel X W) (Q : Kernel W X) [IsMarkovKernel D] [IsMarkovKernel Q]
    (z f : X → ℝ) (B : ℝ → X → ℝ) (H K : ℝ) : Prop where
  nonneg : 0 ≤ K
  measurable : Measurable (Function.uncurry B)
  bound : ∀ s x, |B s x| ≤ K
  equation : ∀ s ∈ Icc 0 H, ∀ x, B s x =
    Real.exp (-s) * (maskedStep D Q z (Real.exp (-s)) f x -
      (if z x < Real.exp (-s) then f x else 0)) +
    maskedStep D Q z (Real.exp (-s)) (sectionPrimitive B H s) x

theorem section_volterra (D : Kernel X W) (Q : Kernel W X) [IsMarkovKernel D] [IsMarkovKernel Q]
    (hz : Measurable z) (hH : 0 ≤ H) (hf : Measurable f)
    (hC : 0 ≤ C) (hb : ∀ x, |f x| ≤ C) :
    ∃ B, SectionVolterra D Q z f B H (2 * C * Real.exp H) := by
  obtain ⟨B,hm,hb',_,he⟩ := section_primitive_bound D Q hz hH hf hC hb
  exact ⟨B,by positivity,hm,hb',he⟩

omit [MeasurableSpace X] in
theorem sectionPrimitive_const_mul (B : ℝ → X → ℝ) (c H s : ℝ) (x : X) :
    sectionPrimitive (fun t y => c * B t y) H s x = c * sectionPrimitive B H s x :=
  intervalIntegral.integral_const_mul c (fun t => B t x)

theorem maskedStep_const_mul (D : Kernel X W) (Q : Kernel W X) [IsMarkovKernel D] [IsMarkovKernel Q]
    (z : X → ℝ) (a : ℝ) (f : X → ℝ) (c : ℝ) (x : X) :
    maskedStep D Q z a (fun y => c * f y) x = c * maskedStep D Q z a f x := by
  unfold maskedStep
  split
  · unfold sectionStep
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    dsimp only [sectionMean]
    split
    · rfl
    rw [← mul_div_assoc,← integral_const_mul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    by_cases hy : z y < a <;> simp [hy]
  · rw [mul_zero]

namespace SectionVolterra

variable (h : SectionVolterra D Q z f B H K)
include h

theorem support : ∀ s ∈ Icc 0 H, ∀ x, Real.exp (-s) ≤ z x → B s x = 0 := by
  intro s hs x hx
  rw [h.equation s hs x]
  simp [maskedStep,not_lt.mpr hx]

theorem const_mul (c : ℝ) :
    SectionVolterra D Q z (fun x => c * f x) (fun s x => c * B s x) H (|c| * K) := by
  refine ⟨mul_nonneg (abs_nonneg _) h.nonneg, h.measurable.const_mul c, ?_, ?_⟩
  · intro s x
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h.bound s x) (abs_nonneg _)
  intro s hs x
  have hp : sectionPrimitive (fun t y => c * B t y) H s =
      (fun y => c * sectionPrimitive B H s y) := funext (sectionPrimitive_const_mul B c H s)
  rw [h.equation s hs x,hp,maskedStep_const_mul,maskedStep_const_mul]
  split <;> ring

/-- A factorial bound at each depth forces equality on the whole interval. -/
theorem unique (hz : Measurable z) (h' : SectionVolterra D Q z f B' H K') :
    EqOn B B' (Icc 0 H) := by
  let R (s : ℝ) (x : X) := Real.exp (-s) * (maskedStep D Q z (Real.exp (-s)) f x -
    (if z x < Real.exp (-s) then f x else 0))
  have hd (k : ℕ) : ∀ s ∈ Icc 0 H, ∀ x, |B s x - B' s x| ≤ depth H (K+K') k s := by
    induction k with
    | zero =>
      intro s hs x
      simpa [depth] using (abs_sub _ _).trans (add_le_add (h.bound s x) (h'.bound s x))
    | succ k ih =>
      intro s hs x
      have ht := update_distance D Q hz R h.measurable h.bound h'.measurable h'.bound
        hs _ (by unfold depth; fun_prop) ih x
      rw [depth_succ,update,update,ite_eq_left hs,ite_eq_left hs] at ht
      rw [h.equation s hs x,h'.equation s hs x]
      exact ht
  intro s hs
  funext x
  have ht : Tendsto (fun k => depth H (K+K') k s) atTop (𝓝 0) := by
    simpa [depth] using
      (Real.summable_pow_div_factorial (H-s)).tendsto_atTop_zero.const_mul (K+K')
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto' ht (fun k => hd k s hs x)))

theorem primitive_eq (hz : Measurable z) (h' : SectionVolterra D Q z f B' H K') :
    EqOn (sectionPrimitive B H) (sectionPrimitive B' H) (Icc 0 H) := by
  intro s hs
  funext x
  exact intervalIntegral.integral_congr_Ioo_of_le hs.2 fun t ht =>
    congrFun (h.unique hz h' ⟨hs.1.trans ht.1.le,ht.2.le⟩) x

end SectionVolterra
end ParticleReview.Growing
