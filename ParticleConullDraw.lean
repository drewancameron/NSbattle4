module

public import ParticleConullBase
import Mathlib.Probability.Kernel.Representation
import Mathlib.Topology.Order.ProjIcc

/-! # Simulating a conditional law from an independent uniform coordinate -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
open scoped unitInterval
namespace ParticleReview.Conull
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem uniform_draw [StandardBorelSpace Y] [Nonempty Y] (K : Kernel X Y) [IsMarkovKernel K] :
    ∃ f : X → ℝ → Y, Measurable (Function.uncurry f) ∧ ∀ x, unitDraw.map (f x) = K x := by
  obtain ⟨g,hg,hl⟩ := K.exists_measurable_map_eq_unitInterval
  let u := projIcc (0 : ℝ) 1 zero_le_one
  have hu : Measurable u := continuous_projIcc.measurable
  have hm : unitDraw.map u = (volume : Measure I) := by
    have he : unitDraw = (volume : Measure I).map (Subtype.val : I → ℝ) := by
      rw [unitInterval.measurePreserving_coe.map_eq]
      exact Measure.restrict_congr_set Ioo_ae_eq_Icc
    rw [he, Measure.map_map hu measurable_subtype_coe,
      show u ∘ (Subtype.val : I → ℝ) = id from funext (projIcc_val zero_le_one), Measure.map_id]
  refine ⟨fun x => g x ∘ u, hg.comp (measurable_fst.prodMk (hu.comp measurable_snd)), ?_⟩
  intro x
  rw [← Measure.map_map hg.of_uncurry_left hu, hm, hl]

/-- The first coordinate is retained and the second one is sampled conditionally. -/
theorem conditional_pair (μ : Measure X) [IsProbabilityMeasure μ]
    (K : Kernel X Y) [IsMarkovKernel K] {f : X → ℝ → Y}
    (hf : Measurable (Function.uncurry f)) (hl : ∀ x, unitDraw.map (f x) = K x) :
    (μ.prod unitDraw).map (fun p => (p.1, f p.1 p.2)) = μ ⊗ₘ K := by
  have hm : Measurable (fun p : X × ℝ => (p.1, f p.1 p.2)) := measurable_fst.prodMk hf
  ext A hA
  rw [Measure.map_apply hm hA, Measure.prod_apply (hm hA), Measure.compProd_apply hA]
  apply lintegral_congr
  intro x
  rw [← hl, Measure.map_apply hf.of_uncurry_left (measurable_prodMk_left hA)]
  rfl

/-- Each kernel has a jointly measurable draw with its prescribed law at every seed. -/
theorem attempt_draw {d : ℕ} (M : Model d) [StandardBorelSpace Y] [Nonempty Y]
    (K : Kernel X Y) [IsMarkovKernel K] :
    ∃ f : X → Point d × ℝ → Y, Measurable (Function.uncurry f) ∧
      ∀ x, (M.toSamplerData.proposal.prod unitDraw).map (f x) = K x := by
  obtain ⟨g,hg,hl⟩ := uniform_draw K
  refine ⟨fun x => g x ∘ Prod.snd, hg.comp (measurable_fst.prodMk measurable_snd.snd), ?_⟩
  intro x
  rw [← Measure.map_map hg.of_uncurry_left measurable_snd, Measure.map_snd_prod,
    measure_univ, one_smul, hl]

end ParticleReview.Conull
