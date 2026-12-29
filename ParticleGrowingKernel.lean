module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Kernel.CondDistrib
import all ParticleAdaptiveBirth

/-! # Conditional law of a finite family of frozen draws

In G2T.3 condition on the state before the new seed. In the batch
extension a single state determines the draw function for every child,
while the argument blocks have conditional product law. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace ParticleReview.Growing
variable {Ω H Z Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace H] [MeasurableSpace Z]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ν : Measure H} [IsFiniteMeasure ν]
    {Q : Measure Z} [IsProbabilityMeasure Q] {X : Ω → H}

theorem conditional_map {U : Ω → Z}
    (hp : MeasurePreserving (fun ω => (X ω,U ω)) μ (ν.prod Q))
    {F : H × Z → Y} (hF : Measurable F) {W : Ω → Y} (he : ∀ ω, W ω = F (X ω,U ω)) :
    (fun ω => condDistrib W X μ (X ω)) =ᵐ[μ]
      fun ω => Q.map (fun z => F (X ω,z)) := by
  let K : Kernel H Y := {
    toFun h := Q.map fun z => F (h,z)
    measurable' := by
      refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
      have hm (h : H) : Measurable (fun z => F (h,z)) := hF.comp measurable_prodMk_left
      simp_rw [Measure.map_apply (hm _) hE]
      exact measurable_measure_prodMk_left (hF hE)
  }
  let : IsMarkovKernel K :=
    ⟨fun h => (Measure.isProbabilityMeasure_map_iff
      (hF.comp (measurable_prodMk_left (x := h))).aemeasurable).mpr inferInstance⟩
  exact AdaptiveRule.conditional_draw hp hF he K (fun _ => rfl)

theorem conditional_pi {I : Type*} [Fintype I] {U : Ω → I → Z}
    (hp : MeasurePreserving (fun ω => (X ω,U ω)) μ (ν.prod (Measure.pi fun _ => Q)))
    {F : H × Z → Y} (hF : Measurable F) {W : Ω → I → Y}
    (he : ∀ ω i, W ω i = F (X ω,U ω i)) :
    (fun ω => condDistrib W X μ (X ω)) =ᵐ[μ]
      fun ω => Measure.pi (fun _ : I => Q.map (fun z => F (X ω,z))) := by
  let G (p : H × (I → Z)) (i : I) := F (p.1,p.2 i)
  have hG : Measurable G := Measurable.of_eval fun i =>
    hF.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  refine (conditional_map hp hG (W := W) (fun ω => funext (he ω))).trans
    (Filter.Eventually.of_forall fun ω => ?_)
  let f (_i : I) (z : Z) := F (X ω,z)
  have hf i : Measurable (f i) := hF.comp measurable_prodMk_left
  let : ∀ i, IsProbabilityMeasure (Q.map (f i)) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (hf i).aemeasurable).mpr inferInstance
  exact Measure.pi_map_pi (μ := fun _ => Q) (f := f) (fun i => (hf i).aemeasurable)

end ParticleReview.Growing
