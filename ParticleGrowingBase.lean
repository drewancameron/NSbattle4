module

public import ParticleBatchOrder

/-! # A product row for an arbitrary number of simultaneous deaths

The width on row n is encoded by k = K - 1. Each event has a single
tie order and K independent blocks of fresh randomness. G2T.3 applies to
each block separately, with the entire pre-batch survivor pool frozen. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
namespace ParticleReview.Growing
variable {d n : ℕ}

abbrev Width (n : ℕ) := Fin (n+1)
abbrev width (k : Width n) : ℕ := k.val+1
abbrev Slot (k : Width n) := Fin (k.val+1)
abbrev Pool (k : Width n) := Fin (n-k.val+1)

def fraction (k : Width n) : ℝ := (width k : ℝ) / population n

theorem fraction_pos (k : Width n) : 0 < fraction k := by
  unfold fraction width population
  positivity

theorem fraction_lt_one (k : Width n) : fraction k < 1 := by
  unfold fraction population
  rw [div_lt_one (by positivity)]
  exact_mod_cast Nat.succ_lt_succ k.isLt

variable (M : Model d)

abbrev Block (k : Width n) := Pool k × (Fin M.T → Point d × ℝ)
abbrev Event (k : Width n) := OrderCode n × (Slot k → Block M k)
abbrev Noise (k : Width n) := (Label n → Point d) × (ℕ → Event M k)

abbrev blockLaw (k : Width n) : Measure (Block M k) :=
  (uniformFinite (Pool k)).prod
    (Measure.pi fun _ : Fin M.T => M.toSamplerData.proposal.prod unitDraw)

abbrev blocksLaw (k : Width n) : Measure (Slot k → Block M k) :=
  Measure.pi fun _ : Slot k => blockLaw M k

def eventLaw (k : Width n) : Measure (Event M k) :=
  (uniformFinite (OrderCode n)).prod (blocksLaw M k)

instance (k : Width n) : IsProbabilityMeasure (eventLaw M k) := by
  unfold eventLaw
  infer_instance

def runLaw (k : Width n) : Measure (Noise M k) :=
  (Measure.pi fun _ : Label n => M.toSamplerData.prior).prod
    (Measure.infinitePi fun _ : ℕ => eventLaw M k)

instance (k : Width n) : IsProbabilityMeasure (runLaw M k) := by
  unfold runLaw
  infer_instance

end ParticleReview.Growing
