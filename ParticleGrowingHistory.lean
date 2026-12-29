module

public import ParticleGrowingBase

/-! # Revealing a frozen batch one child at a time

For the batch extension of G2T.19, completed batches and the next order
precede all the new seeds. At slot i the entire blocks at slots below i
may also be revealed. The block at i still has its original product law. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
namespace ParticleReview.Growing
variable {d n : ℕ} (M : Model d) (k : Width n)

abbrev History (j : ℕ) :=
  (Label n → Point d) × (Fin j → Event M k) × OrderCode n

def history (j : ℕ) (ω : Noise M k) : History M k j :=
  (ω.1,fun l => ω.2 l.val,(ω.2 j).1)

abbrev pastLaw (j : ℕ) : Measure (History M k j) :=
  (Measure.pi fun _ : Label n => M.toSamplerData.prior).prod
    ((Measure.pi fun _ : Fin j => eventLaw M k).prod (uniformFinite (OrderCode n)))

/-- All k.val+1 new blocks are fresh conditional on the common history. -/
theorem history_fresh_preserving (j : ℕ) :
    MeasurePreserving (fun ω : Noise M k => (history M k j ω, (ω.2 j).2))
      (runLaw M k) ((pastLaw M k j).prod (blocksLaw M k)) := by
  let μ := eventLaw M k
  let I := Measure.pi fun _ : Label n => M.toSamplerData.prior
  let P := Measure.pi fun _ : Fin j => μ
  let O := uniformFinite (OrderCode n)
  let R := blocksLaw M k
  have hsplit : MeasurePreserving (fun w : ℕ → Event M k =>
      ((fun l : Fin j => w l.val), w j)) (Measure.infinitePi fun _ : ℕ => μ) (P.prod μ) := by
    have h := Measure.measurePreserving_swap.comp ((measurePreserving_piFinSuccAbove
      (fun _ : Fin (j+1) => μ) (Fin.last j)).comp (prefix_preserving μ (j+1)))
    convert h using 1
    funext w
    change ((fun l : Fin j => w l.val), w j) =
      ((fun l : Fin j => w ((Fin.last j).succAbove l).val), w j)
    simp
  have hblocks := (MeasurePreserving.id I).prod hsplit
  have hgroup := (MeasurePreserving.id I).prod (measurePreserving_prodAssoc P O R).symm
  exact (measurePreserving_prodAssoc I (P.prod O) R).symm.comp (hgroup.comp hblocks)

abbrev ChildHistory (j : ℕ) (i : Slot k) := History M k j × (Fin i.val → Block M k)

def childHistory (j : ℕ) (i : Slot k) (ω : Noise M k) : ChildHistory M k j i :=
  (history M k j ω, fun l => (ω.2 j).2 ⟨l.val,l.isLt.trans i.isLt⟩)

/-- Moving one coordinate of a finite product to the end leaves all
earlier coordinates unchanged. -/
private theorem prefix_fresh {A Z : Type*} [MeasurableSpace A] [MeasurableSpace Z]
    (P : Measure A) [IsProbabilityMeasure P] (Q : Measure Z) [IsProbabilityMeasure Q]
    {b : ℕ} (i : Fin (b+1)) :
    ∃ ν : Measure (A × (Fin i.val → Z)), IsProbabilityMeasure ν ∧
      MeasurePreserving (fun p : A × (Fin (b+1) → Z) =>
        ((p.1, fun l : Fin i.val => p.2 ⟨l.val,l.isLt.trans i.isLt⟩),p.2 i))
        (P.prod (Measure.pi fun _ => Q)) (ν.prod Q) := by
  let R := Measure.pi (fun _ : Fin b => Q)
  let T (x : Fin b → Z) (l : Fin i.val) := x ⟨l.val,l.isLt.trans_le (Nat.le_of_lt_succ i.isLt)⟩
  have ht : Measurable T := Measurable.of_eval fun _ => measurable_pi_apply _
  have hp : MeasurePreserving T R (R.map T) := ⟨ht,rfl⟩
  have hsplit := Measure.measurePreserving_swap.comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin (b+1) => Q) i)
  have h := ((hp.prod (MeasurePreserving.id Q)).comp hsplit)
  refine ⟨P.prod (R.map T), by infer_instance, ?_⟩
  convert (measurePreserving_prodAssoc P (R.map T) Q).symm.comp
    ((MeasurePreserving.id P).prod h) using 1
  funext p
  change ((p.1, _),p.2 i) =
    ((p.1,fun l : Fin i.val => p.2 (i.succAbove
      ⟨l.val,l.isLt.trans_le (Nat.le_of_lt_succ i.isLt)⟩)), p.2 i)
  congr 2
  funext l
  rw [Fin.succAbove_of_castSucc_lt i ⟨l.val, l.isLt.trans_le (Nat.le_of_lt_succ i.isLt)⟩ l.isLt]
  rfl

theorem childHistory_fresh_preserving (j : ℕ) (i : Slot k) :
    ∃ ν : Measure (ChildHistory M k j i), IsProbabilityMeasure ν ∧
      MeasurePreserving (fun ω : Noise M k => (childHistory M k j i ω, (ω.2 j).2 i))
        (runLaw M k) (ν.prod (blockLaw M k)) := by
  obtain ⟨ν,hν,h⟩ := prefix_fresh (pastLaw M k j) (blockLaw M k) i
  exact ⟨ν,hν,h.comp (history_fresh_preserving M k j)⟩

end ParticleReview.Growing
