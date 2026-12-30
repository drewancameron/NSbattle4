module

public import ParticleSectionPrimitivePicard

/-! # The backward response for exact shared sections

For the completed total the direct forcing is a difference of two
strictly masked tests. The second term in the equation is itself
strictly masked. Consequently the integrand vanishes as soon as the
moving cut reaches a point, even at a null section.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace ParticleReview.Growing

variable {X W : Type} [MeasurableSpace X] [MeasurableSpace W]
    (D : Kernel X W) (Q : Kernel W X) [IsMarkovKernel D] [IsMarkovKernel Q]
    {z f : X → ℝ} {H C : ℝ}

/-- The deterministic integrand with an explicit bound in terms of the
mark and the horizon. No bounds on reciprocal section masses are needed. -/
theorem section_primitive_bound (hz : Measurable z) (hH : 0 ≤ H)
    (hf : Measurable f) (hC : 0 ≤ C) (hb : ∀ x, |f x| ≤ C) :
    ∃ B : ℝ → X → ℝ, Measurable (Function.uncurry B) ∧
      (∀ s x, |B s x| ≤ 2 * C * Real.exp H) ∧
      (∀ s ∈ Icc 0 H, ∀ x, Real.exp (-s) ≤ z x → B s x = 0) ∧
      ∀ s ∈ Icc 0 H, ∀ x, B s x =
        Real.exp (-s) * (maskedStep D Q z (Real.exp (-s)) f x -
          (if z x < Real.exp (-s) then f x else 0)) +
        maskedStep D Q z (Real.exp (-s)) (sectionPrimitive B H s) x := by
  let r (s : ℝ) := Real.exp (-s)
  let R (s : ℝ) (x : X) := r s * (maskedStep D Q z (r s) f x -
    (if z x < r s then f x else 0))
  have hr : Measurable r := measurable_id.neg.exp
  have hm : Measurable (Function.uncurry R) :=
    (hr.comp measurable_fst).mul
      ((measurable_maskedStep_param D Q hz hr (B := fun _ => f) (hf.comp measurable_snd)).sub
        (Measurable.ite (measurableSet_lt (hz.comp measurable_snd) (hr.comp measurable_fst))
          (hf.comp measurable_snd) measurable_const))
  have hbound (s) (hs : s ∈ Icc 0 H) (x) : |R s x| ≤ 2 * C := by
    have h1 : |r s| ≤ 1 := by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.1)
    unfold R
    rw [abs_mul,two_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) h1).trans ((abs_sub _ _).trans
      (add_le_add (abs_maskedStep_le D Q hz _ hb x) ?_))
    split
    · exact hb x
    · rwa [abs_zero]
  obtain ⟨B,hB,hb',he⟩ := section_picard D Q hz hH hm (by positivity) hbound
  refine ⟨B,hB,hb',?_,he⟩
  intro s hs x hx
  rw [he s hs x]
  simp [R,r,maskedStep,not_lt.mpr hx]

/-- Existence for every bounded measurable mark at each deterministic horizon. -/
theorem section_primitive (hz : Measurable z) (hH : 0 ≤ H)
    (hf : Measurable f) (hC : 0 ≤ C) (hb : ∀ x, |f x| ≤ C) :
    ∃ B : ℝ → X → ℝ, ∃ K : ℝ, 0 ≤ K ∧ Measurable (Function.uncurry B) ∧
      (∀ s x, |B s x| ≤ K) ∧
      (∀ s ∈ Icc 0 H, ∀ x, Real.exp (-s) ≤ z x → B s x = 0) ∧
      ∀ s ∈ Icc 0 H, ∀ x, B s x =
        Real.exp (-s) * (maskedStep D Q z (Real.exp (-s)) f x -
          (if z x < Real.exp (-s) then f x else 0)) +
        maskedStep D Q z (Real.exp (-s)) (sectionPrimitive B H s) x := by
  obtain ⟨B,hB⟩ := section_primitive_bound D Q hz hH hf hC hb
  exact ⟨B,2 * C * Real.exp H,by positivity,hB⟩

end ParticleReview.Growing
