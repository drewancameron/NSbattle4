module

public import ParticleLocationDefs

/-! # Pulling a location family back along a measure-preserving map

A symmetric density on `E` with respect to `π` gives one on `X` with
respect to `μ` whenever `f : X → E` is measurable and pushes `μ` forward
to `π`. The pulled density is `F.w p (f a) (f b)`. The bound, the mass
budget and the variation constant are unchanged. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Location

namespace Family
variable {E X : Type*} [MeasurableSpace E] [MeasurableSpace X]
  {π : Measure E} {μ : Measure X}

/-- Change of variables for a measurable real integrand along a map
pushing `μ` forward to `π`. -/
theorem integral_comp_of_map {f : X → E} (hf : Measurable f) (hp : μ.map f = π)
    {g : E → ℝ} (hg : Measurable g) : (∫ x, g (f x) ∂μ) = ∫ y, g y ∂π := by
  rw [← hp]
  exact (integral_map hf.aemeasurable hg.aestronglyMeasurable).symm

/-- Change of variables for a measurable extended integrand restricted
to the preimage of a measurable set. -/
theorem setLIntegral_comp_of_map {f : X → E} (hf : Measurable f) (hp : μ.map f = π)
    {g : E → ENNReal} (hg : Measurable g) {A : Set E} (hA : MeasurableSet A) :
    (∫⁻ x in f ⁻¹' A, g (f x) ∂μ) = ∫⁻ y in A, g y ∂π := by
  rw [← hp]
  exact (setLIntegral_map hA hg hf).symm

/-- The family on `X` with density `F.w p (f a) (f b)`. -/
def pull (F : Family E π) (f : X → E) (hf : Measurable f) (hp : μ.map f = π) :
    Family X μ where
  w := fun p a b => F.w p (f a) (f b)
  measurable := F.measurable.comp
    (measurable_fst.prodMk
      ((hf.comp (measurable_fst.comp measurable_snd)).prodMk
        (hf.comp (measurable_snd.comp measurable_snd))))
  symm := fun p a b => F.symm p (f a) (f b)
  nonneg := fun p a b => F.nonneg p (f a) (f b)
  bound := F.bound
  one_le := F.one_le
  le := fun p a b => F.le p (f a) (f b)
  mass := fun p a => by
    rw [integral_comp_of_map hf hp (F.section_measurable p (f a))]
    exact F.mass p (f a)
  lip := F.lip
  pos := F.pos
  variation := fun p q a => by
    have h := integral_comp_of_map hf hp
      (g := fun y => |F.w p (f a) y - F.w q (f a) y|)
      (continuous_abs.measurable.comp
        ((F.section_measurable p (f a)).sub (F.section_measurable q (f a))))
    rw [h]
    exact F.variation p q (f a)

@[simp] theorem pull_w (F : Family E π) (f : X → E) (hf : Measurable f)
    (hp : μ.map f = π) (p : Gate.Shape) (a b : X) :
    (F.pull f hf hp).w p a b = F.w p (f a) (f b) := rfl

@[simp] theorem pull_bound (F : Family E π) (f : X → E) (hf : Measurable f)
    (hp : μ.map f = π) : (F.pull f hf hp).bound = F.bound := rfl

@[simp] theorem pull_lip (F : Family E π) (f : X → E) (hf : Measurable f)
    (hp : μ.map f = π) : (F.pull f hf hp).lip = F.lip := rfl

/-- The pulled section has the same integral as the original section
at an arbitrary seed of `E`. -/
theorem pull_integral (F : Family E π) (f : X → E) (hf : Measurable f)
    (hp : μ.map f = π) (p : Gate.Shape) (a : E) :
    (∫ x, F.w p a (f x) ∂μ) = ∫ y, F.w p a y ∂π :=
  integral_comp_of_map hf hp (F.section_measurable p a)

/-- The restricted version for the moving part of the kernel: the mass
sent by the pulled density into a preimage equals the mass sent by the
original density into the set. -/
theorem pull_lintegral (F : Family E π) (f : X → E) (hf : Measurable f)
    (hp : μ.map f = π) (p : Gate.Shape) (a : E) {A : Set E} (hA : MeasurableSet A) :
    (∫⁻ x in f ⁻¹' A, ENNReal.ofReal (F.w p a (f x)) ∂μ)
      = ∫⁻ y in A, ENNReal.ofReal (F.w p a y) ∂π :=
  setLIntegral_comp_of_map hf hp (F.section_measurable p a).ennreal_ofReal hA

/-- The same identity stated for the pulled family at a seed of `X`. -/
theorem pull_lintegral_seed (F : Family E π) (f : X → E) (hf : Measurable f)
    (hp : μ.map f = π) (p : Gate.Shape) (a : X) {A : Set E} (hA : MeasurableSet A) :
    (∫⁻ x in f ⁻¹' A, ENNReal.ofReal ((F.pull f hf hp).w p a x) ∂μ)
      = ∫⁻ y in A, ENNReal.ofReal (F.w p (f a) y) ∂π :=
  F.pull_lintegral f hf hp p (f a) hA

/-- The pulled mass at a seed of `X` equals the original mass at its image. -/
theorem pull_mass_eq (F : Family E π) (f : X → E) (hf : Measurable f)
    (hp : μ.map f = π) (p : Gate.Shape) (a : X) :
    (∫ x, (F.pull f hf hp).w p a x ∂μ) = ∫ y, F.w p (f a) y ∂π :=
  F.pull_integral f hf hp p (f a)

end Family
end ParticleReview.Location
