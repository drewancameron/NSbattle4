module

public import ParticleSectionResponse
import EvidenceOuterConcentration

/-! # Exact second moment of the initial section fluctuation

On every direct row the initial cloud has the prior product law.
Scaling its centred empirical mean by the square root of the population
cancels the inverse population factor in its variance.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Growing
open Pool EvidenceAuxiliary

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]

theorem section_initial_second (π : Measure X) (μ : Measure Ω)
    [IsProbabilityMeasure π] [IsProbabilityMeasure μ] {f : X → ℝ}
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1) (n : ℕ) :
    MemLp (sectionInitial (Ω := Ω) π f n) 2 (directLaw π μ n) ∧
    (∫ ζ, sectionInitial π f n ζ ∂directLaw π μ n) = 0 ∧
    (∫ ζ, (sectionInitial π f n ζ)^2 ∂directLaw π μ n) = variance f π := by
  let P := Measure.pi fun _ : Label n => π
  let A := EvidenceAuxiliary.average (n+2) f
  let Z (v : Label n → X) := Real.sqrt (population n) * (A v - ∫ x, f x ∂π)
  have hn : 0 < n + 2 := by omega
  have hN : 0 < population n := by unfold population; positivity
  have hcard : (↑(n+2) : ℝ) = population n := by simp [population]
  have hrow : HasLaw (fun ζ : DirectNoise X Ω n => ζ.1) P (directLaw π μ n) :=
    measurePreserving_fst.hasLaw
  have hA : MemLp A 2 P := by
    have hm : Measurable A :=
      (Finset.measurable_sum _ fun i _ => hf.comp (measurable_pi_apply i)).div_const _
    exact .of_bound hm.aestronglyMeasurable 1 (ae_of_all _ (abs_average_le hn bf))
  have hZ : MemLp Z 2 P := (hA.sub (memLp_const _)).const_mul _
  obtain ⟨h₁,h₂⟩ := average_moments π hn (f := f) ⟨hf,1,bf⟩
  have hmean : (∫ v, Z v ∂P) = 0 := by
    unfold Z
    rw [integral_const_mul, integral_sub (hA.integrable one_le_two) (integrable_const _),
      integral_const, probReal_univ, one_smul]
    exact congrArg (Real.sqrt (population n) * ·) (sub_eq_zero.mpr h₁) |>.trans (mul_zero _)
  have hvar : variance Z P = variance f π := by
    unfold Z
    rw [variance_const_mul,Real.sq_sqrt hN.le,variance_sub_const hA.aestronglyMeasurable]
    change population n * variance (EvidenceAuxiliary.average (n+2) f) (Measure.pi fun _ : Fin (n+2) => π) = _
    rw [h₂,hcard,mul_inv_cancel_left₀ hN.ne']
  rw [variance_eq_sub hZ,hmean,zero_pow (by decide : 2 ≠ 0),sub_zero] at hvar
  have he : sectionInitial (Ω := Ω) π f n = Z ∘ Prod.fst := by
    funext ζ
    simp only [sectionInitial,Z,Function.comp_apply,A,EvidenceAuxiliary.average,hcard]
  rw [he]
  exact ⟨hrow.memLp_comp hZ,(hrow.integral_comp hZ.aestronglyMeasurable).trans hmean,
    (hrow.integral_comp hZ.integrable_sq.aestronglyMeasurable).trans hvar⟩

end ParticleReview.Growing
