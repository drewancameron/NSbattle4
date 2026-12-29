module

public import ParticleRandomRankRunScore
public import ParticleConullRead

/-! # Attempted points and selected labels on the whole trajectory

Index candidates by the event and the primitive attempt, before the
strict test. Include rejected candidates in all pairwise comparisons.
At a fixed event the alternative comparator selects the same label,
so reading the slot before or after the update yields the same point. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
namespace ParticleReview
namespace RandomRank
variable {E : Type*} {B : Set E} {d : ℕ} {M : Model d}

theorem AllIn.attempt {D : Fin M.T → E → Point d × ℝ → E}
    {w : Fin M.T → Point d × ℝ} {x : E}
    (h : AllIn B (proposals D id w) x) (accept : E → Prop) (i : Fin M.T) :
    D i (((proposals D id w).take i.val).foldl (choose accept) x) (w i) ∈ B := by
  let l := proposals D id w
  have hi : i.val < l.length := by simp [l, proposals]
  have hs : AllIn B (l.take i.val ++ l[i.val] :: l.drop (i.val + 1)) x := by
    rw [List.getElem_cons_drop, List.take_append_drop]
    exact h
  have he : l[i.val] = fun y => D i y (w i) := by
    simp only [l, proposals, List.getElem_map, List.getElem_finRange, id_eq]
    rfl
  rw [he] at hs
  exact AllIn.candidate accept hs

/-- Event j deletes at time j-1. Read the selected slot at time k. -/
def orderedSlot (R : E → E → Prop) (n : ℕ) (s : RankPresentation.Sequence E n) (j k : ℕ) :=
  (s k).1 (orderedVictim R (s (j-1)).1 (s (j-1)).2.1)

end RandomRank

open RandomRank
namespace Conull.Presentation
variable {d : ℕ} {M : Model d} {S : RefreshSchedule M} {E : Type*} [MeasurableSpace E]
  (P : Presentation S E) (D : Fin M.T → E → Point d × ℝ → E)
  {π : Measure E} {z : E → ℝ} {K : Fin M.T → Kernel E E} {B : Set E}

/-- Candidate at primitive index i in the block immediately after k
completed events. Its seed includes exactly the preceding decisions. -/
def simAttempt (n : ℕ) (ζ : TargetNoise M E n) (k : ℕ) (i : Fin M.T) : E :=
  let X := P.simLive D n ζ k
  let e := ζ.2 k
  let v := P.victim X e.1
  let x := X (v.succAbove e.2.1)
  let w : Fin M.T → Point d × ℝ := e.2.2
  let a := fun y => P.likelihood (X v) < P.likelihood y
  D i (((proposals D id w).take i.val).foldl (choose a) x) (w i)

/-- Every live point and every attempted destination at every event. -/
def simVisited (n : ℕ) (ζ : TargetNoise M E n) : Set E :=
  {x | ∃ k, (∃ j, P.simLive D n ζ k j = x) ∨ ∃ i, P.simAttempt D n ζ k i = x}

variable {D}

theorem simVisited_in (h : P.Realizes π z K) (hinv : ∀ i, (K i).Invariant π)
    (hD : ∀ i, Measurable (Function.uncurry (D i)))
    (hl : ∀ i, ∀ᵐ y ∂π, (M.toSamplerData.proposal.prod unitDraw).map (D i y) = K i y)
    (hB : ∀ᵐ x ∂π, x ∈ B) (n : ℕ) :
    ∀ᵐ ζ ∂P.targetLaw n, P.simVisited D n ζ ⊆ B := by
  filter_upwards [P.simRun_in_ae h hinv hD hl hB n] with ζ hz
  rintro _ ⟨k, ⟨j,rfl⟩ | ⟨i,rfl⟩⟩
  · exact (hz k j).1
  · let X := P.simLive D n ζ k
    let e := ζ.2 k
    let v := P.victim X e.1
    exact AllIn.attempt (M := M) (hz k (v.succAbove e.2.1)).2
      (fun y => P.likelihood (X v) < P.likelihood y) i

theorem simVisited_order (h : P.Realizes π z K) (hinv : ∀ i, (K i).Invariant π)
    (hD : ∀ i, Measurable (Function.uncurry (D i)))
    (hl : ∀ i, ∀ᵐ y ∂π, (M.toSamplerData.proposal.prod unitDraw).map (D i y) = K i y)
    (hB : ∀ᵐ x ∂π, x ∈ B) (R : E → E → Prop)
    (hR : ∀ x ∈ B, ∀ y ∈ B, R x y ↔ z y < z x) (n : ℕ) :
    ∀ᵐ ζ ∂P.targetLaw n, ∀ x ∈ P.simVisited D n ζ, ∀ y ∈ P.simVisited D n ζ,
      (R x y ↔ z y < z x) ∧ (z x = z y ↔ ¬ R x y ∧ ¬ R y x) := by
  filter_upwards [P.simVisited_in h hinv hD hl hB n] with ζ hz
  intro x hx y hy
  rw [hR x (hz hx) y (hz hy), hR y (hz hy) x (hz hx), not_lt, not_lt]
  exact ⟨Iff.rfl,le_antisymm_iff⟩

theorem simSlots_ordered (h : P.Realizes π z K) (hinv : ∀ i, (K i).Invariant π)
    (hD : ∀ i, Measurable (Function.uncurry (D i)))
    (hl : ∀ i, ∀ᵐ y ∂π, (M.toSamplerData.proposal.prod unitDraw).map (D i y) = K i y)
    (hB : ∀ᵐ x ∂π, x ∈ B) (R : E → E → Prop)
    (hR : ∀ x ∈ B, ∀ y ∈ B, R x y ↔ z y < z x) (n : ℕ) :
    ∀ᵐ ζ ∂P.targetLaw n,
      (∀ k, P.victim (P.simLive D n ζ k) (ζ.2 k).1 =
        orderedVictim R (orderedLive M D R n ζ k) (ζ.2 k).1) ∧
      ∀ j k, P.traceSlot n (P.simSequence D n ζ) j k =
        orderedSlot R n (orderedSequence M D R n ζ) j k := by
  filter_upwards [P.simSequence_ordered h hinv hD hl hB R hR n,
    P.simRun_in_ae h hinv hD hl hB n] with ζ he hz
  have hr : ∀ x ∈ B, ∀ y ∈ B, R x y ↔ P.rank y < P.rank x := by
    rw [h.2.1]
    exact hR
  have hv (k : ℕ) := P.orderedVictim_eq hr _ (fun j => (hz k j).1) (ζ.2 k).1
  constructor
  · intro k
    have hX : P.simLive D n ζ k = orderedLive M D R n ζ k :=
      congrArg Prod.fst (congrFun he k)
    rw [← hX, hv]
  · intro j k
    rw [← he]
    simp only [orderedSlot, traceSlot, simSequence, hv]

end Conull.Presentation
end ParticleReview
