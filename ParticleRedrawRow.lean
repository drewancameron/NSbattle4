module

public import ParticleRedrawDiscount
public import ParticleRedrawBias
import all ConditionalBirth

/-! # Exact finite-row bias under one reversible prior redraw

The initial pair consists of two independent prior ranks. The first
test of the strict threshold is made on that pair, before any deletion. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Set
namespace ParticleReview
variable {d : ℕ} (M : Model d) {a : ℝ}

theorem redraw_initial (a : ℝ) :
    (∫ ω, redrawTest M (redrawValue a) ω.1 ∂runLaw M.toSamplerData 0) =
       ∫ x in Ioo (0:ℝ) 1, ∫ y in Ioo (0:ℝ) 1, redrawValue a x y := by
  let ν := volume.restrict (Ioo (0:ℝ) 1)
  let μ := runLaw M.toSamplerData 0
  have hp : MeasurePreserving M.mass M.prior ν := ⟨M.measurable_mass,M.map_mass⟩
  have hf : MeasurePreserving Prod.fst μ (Measure.pi fun _ : Label 0 => M.prior) :=
    measurePreserving_fst
  have h := (hp.prod hp).comp ((measurePreserving_finTwoArrow M.prior).comp hf)
  obtain ⟨B,hB⟩ := redrawValue_bounded a
  let W := fun p : ℝ × ℝ => redrawValue a p.1 p.2
  have hi : Integrable W (ν.prod ν) := .of_bound
    (measurable_redrawValue a).aestronglyMeasurable B (ae_of_all _ fun _ => hB _ _)
  exact (integral_pullback h (measurable_redrawValue a)).trans (integral_prod W hi)

theorem redrawHit_bias (hT : M.T = 1) (ha : a ∈ Ioo (0:ℝ) 1) :
    (∫ ω, (1/2:ℝ)^redrawHit M a ω ∂runLaw M.toSamplerData 0) - a = redrawBias a ∧
      0 < redrawBias a := by
  rw [redraw_discount M hT ha,redraw_initial]
  exact ⟨redrawValue_mean ha,redrawBias_pos ha⟩

end ParticleReview
