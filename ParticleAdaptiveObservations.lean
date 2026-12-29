module

public import ParticleAdaptiveRecords

/-! # Observations from a single adaptive run

Use the exact widths of the deleted points and the entire live population
after replacement. Only record and moving-cut coordinates interpolate births.
-/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory
namespace ParticleReview.AdaptiveRule

variable {d m l : ℕ} {M : Model d} (A : AdaptiveRule M) (F : Tests M m l)

/-- Weight each deletion by the exact difference of consecutive remaining weights. -/
def dead (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, eventWeight n (i+1) * M.likelihood (A.deleted n ω (i+1))

/-- Use the live labels after replacement, counting every copy. -/
def remainder (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) : ℝ :=
  remainingWeight n k * A.liveMean n ω k M.likelihood

def totalAtIndex (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) : ℝ :=
  dead A n ω k + remainder A n ω k

def hitExists (n : ℕ) (ω : Noise M.toSamplerData n) (δ : ℝ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ remainder A n ω k < δ * dead A n ω k

/-- First strict post-replacement hit, with zero reserved for an empty hitting set. -/
def hitIndex (n : ℕ) (ω : Noise M.toSamplerData n) (δ : ℝ) : ℕ := by
  classical
  exact if h : hitExists A n ω δ then Nat.find h else 0

/-- The moving cut acts on the initial particles and every recorded birth. -/
def observe (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) : Coord m l → ℝ
  | .record i => A.recordAt n ω t (F.record i)
  | .cut i => A.recordAt n ω t (cutTest M (r t) (F.base i))
  | .current => A.currentMass n ω (completed n t)
  | .revealed => A.revealedMass n ω (completed n t)
  | .currentClock => -Real.log (A.currentMass n ω (completed n t))
  | .revealedClock => -Real.log (A.revealedMass n ω (completed n t))
  | .live i => A.liveMean n ω (completed n t) (F.base i)
  | .evidence => totalAtIndex A n ω (completed n t)

def scaled (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) (c : Coord m l) : ℝ :=
  Real.sqrt (population n) * (observe A F n ω t c - centre M F t c)

/-- Append the three evidence coordinates from the same adaptive run. -/
def extended (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) : Coord m l ⊕ EvidencePart → ℝ
  | .inl c => scaled A F n ω t c
  | .inr .dead => Real.sqrt (population n) * (dead A n ω (completed n t) - deadCentre M t)
  | .inr .remainder => Real.sqrt (population n) *
      (remainder A n ω (completed n t) - remainderCentre M t)
  | .inr .total => scaled A F n ω t .evidence

end ParticleReview.AdaptiveRule
