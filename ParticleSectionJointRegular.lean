module

public import ParticleSectionResponse

/-! # Regularity and scaling of the deterministic backward curve

The curve for the original bounded mark is measurable at each time,
uniformly bounded and globally Lipschitz in time, including times
outside the horizon. Multiplying the mark by any real constant, of
either sign or zero, scales the curve by that constant and the
response variance by its square.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set Filter Topology
open Real (exp sqrt)
namespace ParticleReview.Growing
open Pool Location

variable {X W : Type} [MeasurableSpace X] [MeasurableSpace W]

private theorem regularClamp_mem {H : ℝ} (hH : 0 ≤ H) (t : ℝ) : sectionClamp H t ∈ Icc 0 H :=
  ⟨le_min (le_max_right _ _) hH,min_le_right _ _⟩

/-- The extended curve only reads the clamped time. -/
private theorem sectionBackwardCurve_clamp (D : Kernel X W) (Q : Kernel W X)
    [IsMarkovKernel D] [IsMarkovKernel Q] (z g : X → ℝ) {H : ℝ} (hH : 0 ≤ H) (t : ℝ) (x : X) :
    sectionBackwardCurve D Q z g H t x =
      sectionBackwardCurve D Q z g H (sectionClamp H t) x := by
  have hs := regularClamp_mem hH t
  have he : sectionClamp H (sectionClamp H t) = sectionClamp H t :=
    (congrArg (fun v => min v H) (max_eq_left hs.1)).trans (min_eq_left hs.2)
  simp only [sectionBackwardCurve,sectionBackwardTest,he]

/-- Measurability, one bound and one Lipschitz constant for the curve of
the original mark, at all real times. -/
theorem sectionBackwardCurve_regular (D : Kernel X W) (Q : Kernel W X)
    [IsMarkovKernel D] [IsMarkovKernel Q] {z f : X → ℝ} {H : ℝ}
    (hz : Measurable z) (hH : 0 ≤ H) (hf : Measurable f) (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    let G := sectionBackwardCurve D Q z f H
    (∀ t, Measurable (G t)) ∧ (∃ C : ℝ, ∀ t x, |G t x| ≤ C) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ s t x, |G s x - G t x| ≤ K * |s-t| := by
  obtain ⟨c,B,K,G,hc,E,_,hm,hu,hl,hg⟩ := section_scaled_curve D Q hz hH hf hb
  have hk := E.nonneg
  show (∀ t, Measurable (sectionBackwardCurve D Q z f H t)) ∧
    (∃ C : ℝ, ∀ t x, |sectionBackwardCurve D Q z f H t x| ≤ C) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ s t x,
        |sectionBackwardCurve D Q z f H s x - sectionBackwardCurve D Q z f H t x| ≤ K * |s-t|
  rw [hg]
  refine ⟨fun t => (hm t).const_mul c,⟨c,fun t x => ?_⟩,c * (1+K),by positivity,fun s t x => ?_⟩
  · show |c * G t x| ≤ c
    rw [abs_mul,abs_of_pos hc]
    exact mul_le_of_le_one_right hc.le (hu t x)
  · show |c * G s x - c * G t x| ≤ c * (1+K) * |s-t|
    rw [← mul_sub,abs_mul,abs_of_pos hc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hl s t x) hc.le

/-- The curve is homogeneous in the mark at every real time, for every
real constant. -/
theorem sectionBackwardCurve_mul (D : Kernel X W) (Q : Kernel W X)
    [IsMarkovKernel D] [IsMarkovKernel Q] {z f : X → ℝ} {H : ℝ}
    (hz : Measurable z) (hH : 0 ≤ H) (hf : Measurable f) (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C)
    (c t : ℝ) (x : X) :
    sectionBackwardCurve D Q z (fun x => c * f x) H t x =
      c * sectionBackwardCurve D Q z f H t x := by
  obtain ⟨k,V⟩ := sectionIntegrand_spec D Q hz hH hf hb
  have hs := regularClamp_mem hH t
  rw [sectionBackwardCurve_clamp D Q z (fun x => c * f x) hH t x,
    sectionBackwardCurve_clamp D Q z f hH t x,(V.const_mul c).curve_eq hz hs x,
    V.curve_eq hz hs x,sectionPrimitive_const_mul]
  ring

/-- The response variance is quadratic in the mark. -/
theorem sectionResponseVariance_mul (π : Measure X) (D : Kernel X W) (Q : Kernel W X)
    [IsMarkovKernel D] [IsMarkovKernel Q] {z f : X → ℝ} {H : ℝ}
    (hz : Measurable z) (hH : 0 ≤ H) (hf : Measurable f) (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C)
    (c : ℝ) :
    sectionResponseVariance π D Q z (fun x => c * f x) H =
      c^2 * sectionResponseVariance π D Q z f H := by
  have he : sectionBackwardCurve D Q z (fun x => c * f x) H =
      fun t x => c * sectionBackwardCurve D Q z f H t x :=
    funext fun t => funext fun x => sectionBackwardCurve_mul D Q hz hH hf hb c t x
  simp only [sectionResponseVariance,he,section_variance_scale]

end ParticleReview.Growing
