module

public import RefreshRecords

/-! # Likelihood ranks on a measurable target space

The target may discard coordinates of the original model. Its initial state and
each proposed destination must be reproducible from the same primitive draws.
The strict order condition also preserves ties, including copied particles. -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace NestedSampling

structure RankPresentation {d : ℕ} {M : Model d} (S : RefreshSchedule M)
    (E : Type*) [MeasurableSpace E] where
  encode : Point d → E
  measurable_encode : Measurable encode
  likelihood : E → ℝ
  measurable_likelihood : Measurable likelihood
  nonneg : ∀ y, 0 ≤ likelihood y
  order : ∀ x y, likelihood (encode x) < likelihood (encode y) ↔ M.mass y < M.mass x
  draw : Fin M.T → E → Point d × ℝ → E
  measurable_draw : ∀ i, Measurable (Function.uncurry (draw i))
  intertwine : ∀ i x w, draw i (encode x) w = encode (S.draw i x w)

namespace RankPresentation
variable {d : ℕ} {M : Model d} {S : RefreshSchedule M} {E : Type*}
  [MeasurableSpace E] (P : RankPresentation S E)

def prior : Measure E := M.prior.map P.encode

instance : IsProbabilityMeasure P.prior :=
  ⟨by rw [prior, Measure.map_apply P.measurable_encode MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

def live (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) : Label n → E :=
  P.encode ∘ S.live n ω k

def birth (n : ℕ) (ω : Noise M.toSamplerData n) (j : ℕ) : E :=
  P.encode (S.birth n ω j)

end RankPresentation
end NestedSampling
