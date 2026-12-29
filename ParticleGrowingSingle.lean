module

public import ParticleGrowingSingleLaw
public import ParticleGrowingRow
public import ParticleGrowingSelectionOrder

/-! # Exact agreement with the scheduled row at width one

The projection in singleNoise_preserving preserves the law. This file
identifies the physical paths under that projection for every input,
including ties, rejections and the initial cloud. The discrete and
sequential deterministic clocks are compared separately. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
namespace ParticleReview.Growing
variable {d n : ℕ} {M : Model d} (S : RefreshSchedule M)

theorem children_single (X : Label n → Point d) (e : Event M (0 : Width n)) :
    children S (0 : Width n) X e 0 =
      S.eventBirth X (singleEvent M n e) (victim M.toSamplerData X e.1) := by
  rw [children, draw, cut, victims_zero, survivor_zero]
  rfl

theorem advance_single (X : Label n → Point d) (e : Event M (0 : Width n)) :
    advance S (0 : Width n) X e =
      let i := victim M.toSamplerData X e.1
      Function.update X i (S.eventBirth X (singleEvent M n e) i) := by
  funext a
  rw [advance, ← children_single]
  by_cases h : a = victim M.toSamplerData X e.1
  · rw [h, Function.update_self]
    exact (congrArg (substitute X (victims M (0 : Width n) X e.1)
      (children S (0 : Width n) X e)) (victims_zero M X e.1 0).symm).trans
        (substitute_at _ _ _ (victims_injective M _ X e.1) 0)
  · rw [Function.update_of_ne h]
    exact substitute_off _ _ _ a fun i => by rw [victims_zero]; exact h

variable (n) (ω : Noise M (0 : Width n))

theorem live_single (j : ℕ) :
    live S (0 : Width n) ω j = S.live n (singleNoise M n ω) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [live, ih, advance_single]; rfl

theorem birth_single (j : ℕ) :
    birth S (0 : Width n) ω j 0 = S.birth n (singleNoise M n ω) j := by
  rw [birth, live_single, children_single]
  rfl

theorem deleted_single (j : ℕ) :
    deleted S (0 : Width n) ω j 0 = S.deleted n (singleNoise M n ω) j := by
  simp only [deleted, live_single, victims_zero]
  rfl

theorem threshold_single (j : ℕ) :
    threshold S (0 : Width n) ω j = M.mass (S.deleted n (singleNoise M n ω) (j+1)) := by
  rw [← deleted_single]
  rfl

end ParticleReview.Growing
