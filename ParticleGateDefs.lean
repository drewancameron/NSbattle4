module

public import ParticleMixDraw

/-! # Symmetric acceptance on a physical proposal

One vector is frozen for the birth. The acceptance probability may depend
on both ends of each attempted move. Its Lipschitz constant in the vector
is uniform over these ends. -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace ParticleReview.Gate

structure FilterFamily (E : Type*) [MeasurableSpace E] (r : ℕ) where
  prob : (Fin r → Mix.Weight) → E → E → Mix.Weight
  measurable : Measurable (fun q : (Fin r → Mix.Weight) × E × E => prob q.1 q.2.1 q.2.2)
  symm : ∀ p x y, prob p x y = prob p y x
  bound : ℝ
  pos : 0 < bound
  lip : ∀ p q x y, |(prob p x y : ℝ) - (prob q x y : ℝ)| ≤ bound * dist p q

variable {E F : Type*} [MeasurableSpace E] [MeasurableSpace F] {r : ℕ}
    (G : FilterFamily E r)

theorem FilterFamily.section_measurable (p : Fin r → Mix.Weight) :
    Measurable (Function.uncurry (G.prob p)) :=
  G.measurable.comp (measurable_const.prodMk measurable_id)

def FilterFamily.pull (f : F → E) (hf : Measurable f) : FilterFamily F r where
  prob p x y := G.prob p (f x) (f y)
  measurable := G.measurable.comp (measurable_fst.prodMk
    ((hf.comp measurable_snd.fst).prodMk (hf.comp measurable_snd.snd)))
  symm _ _ _ := G.symm _ _ _
  bound := G.bound
  pos := G.pos
  lip _ _ _ _ := G.lip _ _ _ _

end ParticleReview.Gate
