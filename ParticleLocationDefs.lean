module

public import ParticleHardMean
public import ParticleGateMatrix

/-! # Symmetric densities for physical location proposals

The moving part has a nonnegative density with respect to the prior.
The integral must be at most one at each seed, but the density itself
can exceed one. The remaining probability stays at the seed. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Location

structure Family (E : Type*) [MeasurableSpace E] (π : Measure E) where
  w : Gate.Shape → E → E → ℝ
  measurable : Measurable (fun z : Gate.Shape × E × E => w z.1 z.2.1 z.2.2)
  symm : ∀ p a b, w p a b = w p b a
  nonneg : ∀ p a b, 0 ≤ w p a b
  bound : ℝ
  one_le : 1 ≤ bound
  le : ∀ p a b, w p a b ≤ bound
  mass : ∀ p a, (∫ b, w p a b ∂π) ≤ 1
  lip : ℝ
  pos : 0 < lip
  variation : ∀ p q a, (∫ b, |w p a b - w q a b| ∂π) ≤ lip * dist p q

namespace Family
variable {E : Type*} [MeasurableSpace E] {π : Measure E} (F : Family E π)

theorem section_measurable (p : Gate.Shape) (a : E) : Measurable (F.w p a) :=
  F.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))

theorem integrable [IsProbabilityMeasure π] (p : Gate.Shape) (a : E) : Integrable (F.w p a) π :=
  .of_bound (F.section_measurable p a).aestronglyMeasurable F.bound
    (ae_of_all _ fun b => by rw [Real.norm_eq_abs,abs_of_nonneg (F.nonneg p a b)]; exact F.le p a b)

end Family
end ParticleReview.Location
