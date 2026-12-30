module

public import ParticleSectionResponse

/-! # Variance checks at time zero and for preserved marks -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace ParticleReview.Growing
open Pool

variable {X W : Type} [MeasurableSpace X] [MeasurableSpace W]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z f : X → ℝ} {H : ℝ}

theorem sectionResponseVariance_zero (π : Measure X) (D : Kernel X W) (Q : Kernel W X)
    [IsMarkovKernel D] [IsMarkovKernel Q] (z f : X → ℝ) :
    sectionResponseVariance π D Q z f 0 = variance f π := by
  have he : sectionBackwardCurve D Q z f 0 0 = f := by
    funext x
    simp [sectionBackwardCurve,sectionBackwardTest,sectionClamp,sectionPrimitive]
  simp only [sectionResponseVariance,he,curveVariance,intervalIntegral.integral_same,add_zero]

theorem SectionVolterra.of_preserved (hfix : ∀ a x, z x ≤ a → sectionStep D Q z a f x = f x)
    (H : ℝ) : SectionVolterra D Q z f (fun _ _ => 0) H 0 := by
  refine ⟨le_rfl,measurable_const,fun _ _ => (abs_zero).le,?_⟩
  intro s _ x
  have ht : maskedStep D Q z (Real.exp (-s)) f x = if z x < Real.exp (-s) then f x else 0 := by
    unfold maskedStep
    split
    · exact hfix _ _ (by order)
    · rfl
  have hz : sectionPrimitive (fun _ _ => 0) H s = (fun _ : X => 0) := by
    funext y
    simp [sectionPrimitive]
  have hm := maskedStep_const_mul D Q z (Real.exp (-s)) f 0 x
  simp only [zero_mul] at hm
  rw [ht,sub_self,mul_zero,hz,hm,zero_add]

theorem sectionResponseVariance_preserved (π : Measure X) (hz : Measurable z)
    (hH : 0 ≤ H) (hfix : ∀ a x, z x ≤ a → sectionStep D Q z a f x = f x) :
    sectionResponseVariance π D Q z f H = variance f π + discountVariance π z H f := by
  have hg (s : ℝ) (hs : s ∈ Icc 0 H) :
      sectionBackwardCurve D Q z f H s = (fun x => Real.exp (-s) * f x) := by
    funext x
    rw [(SectionVolterra.of_preserved hfix H).curve_eq hz hs]
    simp [sectionPrimitive]
  have h0 : sectionBackwardCurve D Q z f H 0 = f := by simpa using hg 0 ⟨le_rfl,hH⟩
  simp only [sectionResponseVariance,h0,curveVariance,discountVariance]
  congr 1
  refine intervalIntegral.integral_congr_Ioo_of_le hH fun t ht => ?_
  rw [hg t ⟨ht.1.le,ht.2.le⟩,sectionVarAt,sectionVarAt]
  simp only [mul_pow]
  rw [integral_const_mul,integral_const_mul,show Real.exp (-2*t) = Real.exp (-t)^2 by
    rw [sq,← Real.exp_add]; congr 1; ring]
  ring

end ParticleReview.Growing
