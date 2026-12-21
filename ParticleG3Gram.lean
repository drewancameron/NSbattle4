module

public import ParticleG3Slot
public import ParticleFamilyEstimate

/-! # A common family Gram matrix for cuts and completed totals -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d}

def g3Gram (X Y : G3Array M) (n : ℕ) (ω : Noise M.toSamplerData n) (t u : ℝ) :=
  (∑ a, X n (completed n t) a ω * Y n (completed n u) a ω) / population n

def G3PairLLN (H : ℝ) (X Y : G3Array M) (K : ℝ → ℝ → ℝ) : Prop :=
  ∀ {t u : ℝ}, t ∈ Icc 0 H → u ∈ Icc 0 H →
    FamilySmall M (fun n ω => g3Gram X Y n ω t u - K t u)

end ParticleReview
