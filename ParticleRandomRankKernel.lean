module

public import ParticleRandomRank
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.Invariance
import all RefreshBalance

/-! # A reversible attempt with a fresh independent coordinate

Before testing the destination rank, take the original target proposal
and a new uniform. The symmetry argument integrates the two coordinate
sections against the original joint law, including any diagonal mass. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.RandomRank
variable {E : Type*} [MeasurableSpace E] (K : Kernel E E)

def augment : Kernel (E × ℝ) (E × ℝ) :=
  Kernel.prodMkRight ℝ K ×ₖ Kernel.const _ unitDraw

variable [IsMarkovKernel K]

instance : IsMarkovKernel (augment K) := by unfold augment; infer_instance

theorem augment_apply (p : E × ℝ) : augment K p = (K p.1).prod unitDraw := by
  rw [augment, Kernel.prod_apply]
  rfl

variable {μ : Measure E} [IsFiniteMeasure μ]

theorem augment_flux {A B : Set (E × ℝ)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (∫⁻ p in A, augment K p B ∂μ.prod unitDraw) =
      ∫⁻ q, unitDraw (Prod.mk q.1 ⁻¹' A) * unitDraw (Prod.mk q.2 ⁻¹' B) ∂μ ⊗ₘ K := by
  have ha := measurable_measure_prodMk_left (ν := unitDraw) hA
  have hb := measurable_measure_prodMk_left (ν := unitDraw) hB
  have hm : Measurable (fun q : E × E =>
      unitDraw (Prod.mk q.1 ⁻¹' A) * unitDraw (Prod.mk q.2 ⁻¹' B)) :=
    (ha.comp measurable_fst).mul (hb.comp measurable_snd)
  rw [← lintegral_indicator hA,
    lintegral_prod _ (((augment K).measurable_coe hB).indicator hA).aemeasurable,
    Measure.lintegral_compProd hm]
  apply lintegral_congr
  intro x
  have he : (fun u : ℝ => A.indicator (fun p => augment K p B) (x,u)) =
      (Prod.mk x ⁻¹' A).indicator (fun _ => (K x).prod unitDraw B) := by
    simp only [augment_apply]
    rfl
  rw [he, lintegral_indicator_const (measurable_prodMk_left hA), Measure.prod_apply hB, mul_comm]
  exact (lintegral_const_mul _ hb).symm

theorem augment_reversible (h : K.IsReversible μ) :
    (augment K).IsReversible (μ.prod unitDraw) := by
  intro A B hA hB
  rw [augment_flux K hA hB, augment_flux K hB hA]
  have ha := measurable_measure_prodMk_left (ν := unitDraw) hA
  have hb := measurable_measure_prodMk_left (ν := unitDraw) hB
  have hs := lintegral_map (μ := μ ⊗ₘ K)
    ((ha.comp measurable_fst).mul (hb.comp measurable_snd)) measurable_swap
  rw [reversible_swap h] at hs
  exact hs.trans (lintegral_congr fun _ => mul_comm _ _)

end ParticleReview.RandomRank
