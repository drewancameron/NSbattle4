module

public import ParticleGateDefs

/-! # Measurable symmetric proposal filters

The simulation, balance and envelope arguments only use joint measurability
and symmetry. Regularity in the parameter can be verified after integration
against the proposal. Pointwise Lipschitz filters are a special case. -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace ParticleReview.Gate

structure Screen (E : Type*) [MeasurableSpace E] (r : ℕ) where
  prob : (Fin r → Mix.Weight) → E → E → Mix.Weight
  measurable : Measurable (fun q : (Fin r → Mix.Weight) × E × E => prob q.1 q.2.1 q.2.2)
  symm : ∀ p x y, prob p x y = prob p y x

variable {E F : Type*} [MeasurableSpace E] [MeasurableSpace F] {r : ℕ}

def FilterFamily.toScreen (G : FilterFamily E r) : Screen E r :=
  ⟨G.prob,G.measurable,G.symm⟩

/-- Existing pointwise filters can still be used directly in the draw and lift API. -/
instance : Coe (FilterFamily E r) (Screen E r) := ⟨FilterFamily.toScreen⟩

variable (G : Screen E r)

theorem Screen.section_measurable (p : Fin r → Mix.Weight) :
    Measurable (Function.uncurry (G.prob p)) :=
  G.measurable.comp (measurable_const.prodMk measurable_id)

def Screen.pull (f : F → E) (hf : Measurable f) : Screen F r where
  prob p x y := G.prob p (f x) (f y)
  measurable := G.measurable.comp (measurable_fst.prodMk
    ((hf.comp measurable_snd.fst).prodMk (hf.comp measurable_snd.snd)))
  symm _ _ _ := G.symm _ _ _

end ParticleReview.Gate
