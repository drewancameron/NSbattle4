module

public import ParticleSliceCells

/-! # Reversibility of conditional exchange and within-cell redraw

Across cells the two fluxes have the same denominator. Within the lower
cell the restricted draws factor symmetrically. In each case the part of
the kernel retaining its input contributes a diagonal term.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
namespace ParticleReview.Slice

variable {X : Type} [MeasurableSpace X] {z : X → ℝ} {c : ℝ}
    (π : Measure X) [IsProbabilityMeasure π] (hz : Measurable z)
    (h : π.map z = unitDraw) (hc : 0 < c) (hu : c ≤ 1/2)

include hz h hc hu in
theorem cond_C : IsProbabilityMeasure π[|C z c] :=
  cond_isProbabilityMeasure (ENNReal.toReal_pos_iff.mp
    (show 0 < π.real (C z c) by rw [mass_C π hz h hc hu]; exact hc)).1.ne'

include hz h hc hu in
theorem cond_U : IsProbabilityMeasure π[|U z c] :=
  cond_isProbabilityMeasure (ENNReal.toReal_pos_iff.mp
    (show 0 < π.real (U z c) by rw [mass_U π hz h hc hu]; exact hc)).1.ne'

instance swap_markov : IsMarkovKernel (swap π hz h hc hu) := by
  refine ⟨fun x => ?_⟩
  rw [swap_apply]
  split
  · exact cond_U π hz h hc hu
  split
  · exact cond_C π hz h hc hu
  · infer_instance

instance inner_markov : IsMarkovKernel (inner π hz h hc hu) := by
  refine ⟨fun x => ?_⟩
  rw [inner_apply]
  split
  · exact cond_C π hz h hc hu
  · infer_instance

omit [IsProbabilityMeasure π] in
private theorem swap_flux (A : Set X) {B : Set X} (hB : MeasurableSet B) :
    (∫⁻ x in A, swap π hz h hc hu x B ∂π) =
      (π (U z c))⁻¹ * π (U z c ∩ B) * π (C z c ∩ A) +
      ((π (C z c))⁻¹ * π (C z c ∩ B) * π (U z c ∩ A) +
        π (((C z c ∪ U z c)ᶜ ∩ B) ∩ A)) := by
  have hC := measurable_C hz c
  have hU := measurable_U hz c
  have hD := (hC.union hU).compl.inter hB
  have e : (fun x => swap π hz h hc hu x B) =
      fun x => (C z c).indicator (fun _ => π[|U z c] B) x +
        ((U z c).indicator (fun _ => π[|C z c] B) x +
          ((C z c ∪ U z c)ᶜ ∩ B).indicator (fun _ => (1:ENNReal)) x) := by
    funext x
    rw [swap_apply]
    by_cases hx : z x < c
    · simp [C,U,hx,not_le.mpr hx]
    by_cases hy : z x ≤ 2*c
    · simp [C,U,hx,hy,not_lt.mp hx]
    by_cases hb : x ∈ B <;> simp [C,U,hx,hy,hb,Measure.dirac_apply' _ hB]
  rw [e, lintegral_add_left (measurable_const.indicator hC),
    lintegral_add_left (measurable_const.indicator hU),
    lintegral_indicator_const hC, lintegral_indicator_const hU, lintegral_indicator_const hD,
    Measure.restrict_apply hC, Measure.restrict_apply hU, Measure.restrict_apply hD,
    cond_apply hU, cond_apply hC, one_mul]

omit [IsProbabilityMeasure π] in
private theorem inner_flux (A : Set X) {B : Set X} (hB : MeasurableSet B) :
    (∫⁻ x in A, inner π hz h hc hu x B ∂π) =
      (π (C z c))⁻¹ * π (C z c ∩ B) * π (C z c ∩ A) +
      π (((C z c)ᶜ ∩ B) ∩ A) := by
  have hC := measurable_C hz c
  have hD := hC.compl.inter hB
  have e : (fun x => inner π hz h hc hu x B) =
      fun x => (C z c).indicator (fun _ => π[|C z c] B) x +
        ((C z c)ᶜ ∩ B).indicator (fun _ => (1:ENNReal)) x := by
    funext x
    rw [inner_apply]
    by_cases hx : z x < c
    · simp [C,hx]
    by_cases hb : x ∈ B <;> simp [C,hx,hb,Measure.dirac_apply' _ hB]
  rw [e, lintegral_add_left (measurable_const.indicator hC),
    lintegral_indicator_const hC, lintegral_indicator_const hD,
    Measure.restrict_apply hC, Measure.restrict_apply hD, cond_apply hC, one_mul]

theorem swap_reversible : (swap π hz h hc hu).IsReversible π := by
  have he : π (U z c) = π (C z c) := by
    rw [← ofReal_measureReal (μ := π) (s := U z c),
      ← ofReal_measureReal (μ := π) (s := C z c), mass_U π hz h hc hu, mass_C π hz h hc hu]
  intro A B hA hB
  rw [swap_flux π hz h hc hu A hB, swap_flux π hz h hc hu B hA, he,
    inter_assoc _ B A, inter_comm B A, ← inter_assoc]
  ring

omit [IsProbabilityMeasure π] in
theorem inner_reversible : (inner π hz h hc hu).IsReversible π := by
  intro A B hA hB
  rw [inner_flux π hz h hc hu A hB, inner_flux π hz h hc hu B hA,
    inter_assoc _ B A, inter_comm B A, ← inter_assoc, mul_right_comm]

end ParticleReview.Slice
