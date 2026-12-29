module

public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.CondDistrib
import all ParticleAdaptiveBirth

/-! # Two draws from a frozen conditional kernel

The common history can include the tie-breaking order. Conditional on
this history the two inputs have product law Q × Q. Both use the same
measurable draw function. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace ParticleReview.Batch

theorem conditional_pair {Ω H Z Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace H] [MeasurableSpace Z]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ν : Measure H} [IsFiniteMeasure ν]
    {Q : Measure Z} [IsProbabilityMeasure Q] {X : Ω → H} {U : Ω → Z × Z}
    (hp : MeasurePreserving (fun ω => (X ω,U ω)) μ (ν.prod (Q.prod Q)))
    {F : H × Z → Y} (hF : Measurable F) {W : Ω → Y × Y}
    (he : ∀ ω, W ω = (F (X ω,(U ω).1),F (X ω,(U ω).2)))
    (K : Kernel H Y) [IsMarkovKernel K] (hK : ∀ h, K h = Q.map fun z => F (h,z)) :
    (fun ω => condDistrib W X μ (X ω)) =ᵐ[μ] fun ω => (K (X ω)).prod (K (X ω)) := by
  let G (p : H × Z × Z) := (F (p.1,p.2.1), F (p.1,p.2.2))
  have hG : Measurable G := (hF.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
    (hF.comp (measurable_fst.prodMk measurable_snd.snd))
  have hk (h : H) : K.prod K h = (Q.prod Q).map fun z => G (h,z) := by
    have hm : Measurable (fun z => F (h,z)) := hF.comp measurable_prodMk_left
    rw [Kernel.prod_apply, hK, Measure.map_prod_map _ _ hm hm]
    rfl
  exact (AdaptiveRule.conditional_draw hp hG he (K.prod K) hk).trans
    (Filter.Eventually.of_forall fun ω => Kernel.prod_apply K K (X ω))

end ParticleReview.Batch
