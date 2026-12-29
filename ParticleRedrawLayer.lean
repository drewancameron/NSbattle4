module

public import ParticleRedrawGeometric
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Averaging the geometric evidence over random deletion paths

No independence assumption enters the layer calculation. Boundedness
of the unit-interval indicators gives a common integrable majorant. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace ParticleReview
variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_geometricTail (l : Ω → ℕ → ℝ) (hm : ∀ j, Measurable (fun ω => l ω j)) :
    Measurable (fun p : Ω × ℝ => geometricTail (l p.1) p.2) := by
  unfold geometricTail geometricEvidence
  apply Measurable.tsum
  intro j
  exact measurable_const.mul (Measurable.ite
    (measurableSet_lt measurable_snd ((hm j).comp measurable_fst))
    measurable_const measurable_const)

theorem integrable_geometricEvidence (μ : Measure Ω) [IsProbabilityMeasure μ]
    (l : Ω → ℕ → ℝ) (hm : ∀ j, Measurable (fun ω => l ω j))
    (hb : ∀ ω j, l ω j ∈ Icc (0:ℝ) 1) :
    Integrable (fun ω => geometricEvidence (l ω)) μ := by
  have he : Measurable (fun ω => geometricEvidence (l ω)) := by
    unfold geometricEvidence
    exact Measurable.tsum (fun j => measurable_const.mul (hm j))
  refine Integrable.of_bound he.aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
  obtain ⟨h₀,h₁⟩ := geometricEvidence_mem (hb ω)
  rw [Real.norm_of_nonneg h₀]
  exact h₁

private theorem integrable_geometricTail_prod (μ : Measure Ω) [IsProbabilityMeasure μ]
    (l : Ω → ℕ → ℝ) (hm : ∀ j, Measurable (fun ω => l ω j)) :
    Integrable (fun p : Ω × ℝ => geometricTail (l p.1) p.2)
      (μ.prod (volume.restrict (Ioo (0:ℝ) 1))) := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0:ℝ) 1)) := ⟨by simp [Real.volume_Ioo]⟩
  refine Integrable.of_bound (measurable_geometricTail l hm).aestronglyMeasurable 1
    (ae_of_all _ fun p => ?_)
  obtain ⟨h₀,h₁⟩ := geometricTail_mem (l p.1) p.2
  rw [Real.norm_of_nonneg h₀]
  exact h₁

theorem integrable_geometricTail_mean (μ : Measure Ω) [IsProbabilityMeasure μ]
    (l : Ω → ℕ → ℝ) (hm : ∀ j, Measurable (fun ω => l ω j)) :
    IntegrableOn (fun u => ∫ ω, geometricTail (l ω) u ∂μ) (Ioo (0:ℝ) 1) :=
  (integrable_geometricTail_prod μ l hm).integral_prod_right

theorem geometricEvidence_integral {μ : Measure Ω} [IsProbabilityMeasure μ]
    (l : Ω → ℕ → ℝ) (hm : ∀ j, Measurable (fun ω => l ω j))
    (hb : ∀ ω j, l ω j ∈ Icc (0:ℝ) 1) :
    (∫ ω, geometricEvidence (l ω) ∂μ) = ∫ u in Ioo (0:ℝ) 1, ∫ ω, geometricTail (l ω) u ∂μ := by
  simp_rw [fun ω => geometricEvidence_layer (hb ω)]
  exact integral_integral_swap (f := fun ω u => geometricTail (l ω) u)
    (integrable_geometricTail_prod μ l hm)

end ParticleReview
