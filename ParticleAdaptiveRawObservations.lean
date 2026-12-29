module

public import ParticleAdaptiveReport

/-! # Target A. Observations determined by a common trajectory prefix

In G2T.7 the current maximum uses the completed cloud and the revealed
mass lags by one event. The history can also use the next birth. The
strict threshold count and all four reports use at most the capped cloud,
including in the absence of clearance. -/

@[expose] public section
noncomputable section
open NestedSampling Set
namespace ParticleReview.AdaptiveRule
variable {d a n : ℕ} {M : Model d}

/-- At a horizon with K completed events the next birth covers the
fractional cell, including when the two rules later separate. -/
structure PrefixAgreement (A B : AdaptiveRule M) {n : ℕ} (ω : Noise M.toSamplerData n)
    (K : ℕ) : Prop where
  live : ∀ j ≤ K+1, A.live n ω j = B.live n ω j
  birth : ∀ j ≤ K+1, A.birth n ω j = B.birth n ω j

namespace PrefixAgreement
variable {A B : AdaptiveRule M} {ω : Noise M.toSamplerData n} {H : ℝ}
    (h : A.PrefixAgreement B ω (completed n H))
include h

theorem recordAt (t : ℝ) (ht : t ∈ Icc 0 H) (f : Point d → ℝ) :
    A.recordAt n ω t f = B.recordAt n ω t f := by
  have hk : completed n t ≤ completed n H :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left ht.2 (by unfold population; positivity))
  have hs : (∑ i ∈ Finset.range (completed n t), f (A.birth n ω (i+1))) =
      ∑ i ∈ Finset.range (completed n t), f (B.birth n ω (i+1)) := by
    refine Finset.sum_congr rfl fun i hi => congrArg f (h.birth _ ?_)
    exact Nat.succ_le_succ ((Finset.mem_range.mp hi).le.trans hk)
  simp only [AdaptiveRule.recordAt, recordMean, hs, h.birth _ (Nat.succ_le_succ hk)]
  rfl

theorem currentMass (k : ℕ) (hk : k ≤ completed n H) :
    A.currentMass n ω k = B.currentMass n ω k := by
  simp only [AdaptiveRule.currentMass, h.live _ (Nat.le_succ_of_le hk)]

theorem cutoffAt (g : CutoffKind) (t : ℝ) (ht : t ∈ Icc 0 H) :
    A.cutoffAt g n ω t = B.cutoffAt g n ω t := by
  have hk : completed n t ≤ completed n H :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left ht.2 (by unfold population; positivity))
  cases g with
  | current => exact h.currentMass _ hk
  | revealed =>
    change A.revealedMass n ω (completed n t) = B.revealedMass n ω (completed n t)
    cases he : completed n t with
    | zero => rfl
    | succ k =>
      rw [A.revealedMass_succ, B.revealedMass_succ]
      exact h.currentMass _ (by omega)

theorem physicalValue (F : Fin a → PhysicalTest d) (t : ℝ) (ht : t ∈ Icc 0 H) :
    A.physicalValue F n ω t = B.physicalValue F n ω t := by
  funext i
  unfold AdaptiveRule.physicalValue physicalObservation
  cases F i <;> simp only [h.recordAt t ht, h.cutoffAt _ t ht]

theorem hit (b : ℝ) : A.hit H b n ω = B.hit H b n ω := by
  unfold AdaptiveRule.hit
  refine congrArg Finset.card (Finset.filter_congr fun k hk => ?_)
  rw [h.currentMass k (Finset.mem_range.mp hk).le]

theorem hitValue (b : ℝ) (f : Point d → ℝ) (i : Fin 4) :
    A.hitValue H b f i n ω = B.hitValue H b f i n ω := by
  simp only [AdaptiveRule.hitValue, h.hit b, liveMean,
    h.live _ (Nat.le_succ_of_le (B.hit_le H b n ω))]

theorem reportValue (q : AdaptiveReport d H) :
    A.reportValue q n ω = B.reportValue q n ω := by
  cases q with
  | physical t g => exact congrFun (h.physicalValue (fun _ : Fin 1 => g) t t.2) 0
  | threshold b hb f hf bf i =>
    simp only [AdaptiveRule.reportValue, reportStatistic, h.hitValue b f i]

end PrefixAgreement
end ParticleReview.AdaptiveRule
