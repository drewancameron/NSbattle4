module

public import ParticleSectionPrimitive

/-! # A single positive scaling for the backward equation

A deterministic bound on the integrand controls the primitive and the
test used for each birth. The same scale accommodates the original mark,
including the identically zero case.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace ParticleReview.Growing

variable {X W : Type} [MeasurableSpace X] [MeasurableSpace W]
    (D : Kernel X W) (Q : Kernel W X) [IsMarkovKernel D] [IsMarkovKernel Q]
    {z f : X → ℝ} {H C : ℝ}

theorem section_primitive_scaled (hz : Measurable z) (hH : 0 ≤ H)
    (hf : Measurable f) (hC : 0 ≤ C) (hb : ∀ x, |f x| ≤ C) :
    ∃ c : ℝ, 0 < c ∧ (∀ x, |f x / c| ≤ 1) ∧
    ∃ B : ℝ → X → ℝ, ∃ K : ℝ, 0 ≤ K ∧ Measurable (Function.uncurry B) ∧
      (∀ s x, |B s x| ≤ K) ∧
      (∀ s ∈ Icc 0 H, ∀ x, Real.exp (-s) ≤ z x → B s x = 0) ∧
      (∀ s ∈ Icc 0 H, ∀ x, |sectionPrimitive B H s x| ≤ 1) ∧
      (∀ s ∈ Icc 0 H, ∀ x, |Real.exp (-s) * (f x / c) + sectionPrimitive B H s x| ≤ 1) ∧
      ∀ s ∈ Icc 0 H, ∀ x, B s x =
        Real.exp (-s) * (maskedStep D Q z (Real.exp (-s)) (fun y => f y / c) x -
          (if z x < Real.exp (-s) then f x / c else 0)) +
        maskedStep D Q z (Real.exp (-s)) (sectionPrimitive B H s) x := by
  let c := 1 + C + 2 * C * Real.exp H * H
  have hc : 0 < c := by unfold c; positivity
  let K := 2 * (C / c) * Real.exp H
  have hK : 0 ≤ K := by unfold K; positivity
  have htotal : C / c + K * H ≤ 1 := by
    rw [show C / c + K * H = (C + 2 * C * Real.exp H * H) / c by unfold K; ring,
      div_le_iff₀ hc, one_mul]
    unfold c
    linarith
  have hd (x) : |f x / c| ≤ C / c := by
    rw [abs_div,abs_of_pos hc]
    exact div_le_div_of_nonneg_right (hb x) hc.le
  obtain ⟨B,hB,hb',hsupp,he⟩ := section_primitive_bound D Q hz hH
    (hf.div_const c) (div_nonneg hC hc.le) hd
  have hp (s) (hs : s ∈ Icc 0 H) (x) : |sectionPrimitive B H s x| ≤ K * H := by
    refine (abs_sectionPrimitive hb' H s x).trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ hs.1) hK
  refine ⟨c,hc,fun x => (hd x).trans ((le_add_of_nonneg_right (mul_nonneg hK hH)).trans htotal),
    B,K,hK,hB,hb',hsupp,fun s hs x =>
      (hp s hs x).trans ((le_add_of_nonneg_left (div_nonneg hC hc.le)).trans htotal),?_,he⟩
  intro s hs x
  refine (abs_add_le _ _).trans ((add_le_add ?_ (hp s hs x)).trans htotal)
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.1))).trans (hd x)

end ParticleReview.Growing
