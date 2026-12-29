module

public import ParticleRandomRankRun
public import ParticleConullSequence

/-! # Implementations correct at almost every seed

On a measurable conull set keep the implementation. Elsewhere use the
draws of the presentation. Every branch of the patched trajectory started
from the prior stays in the set, so removing the patch preserves that
whole trajectory. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
namespace ParticleReview.Conull.Presentation
open RandomRank
variable {d : ℕ} {M : Model d} {S : RefreshSchedule M} {E : Type*} [MeasurableSpace E]
  (P : Presentation S E) {D G : Fin M.T → E → Point d × ℝ → E}
  {π : Measure E} {z : E → ℝ} {K : Fin M.T → Kernel E E} {A B : Set E}

omit [MeasurableSpace E] in
private theorem proposals_congr (he : ∀ x ∈ A, ∀ i, D i x = G i x)
    (w : Fin M.T → Point d × ℝ) (a : E → Prop) (x : E)
    (h : AllIn A (proposals G id w) x) :
    AllIn A (proposals D id w) x ∧
    (proposals D id w).foldl (choose a) x = (proposals G id w).foldl (choose a) x := by
  unfold proposals at *
  revert h
  induction List.finRange M.T generalizing x with
  | nil => exact fun h => ⟨h,rfl⟩
  | cons i l ih =>
    intro h
    simp only [List.map_cons, AllIn, List.foldl_cons] at h ⊢
    have h0 := ih _ h.1
    have h1 := ih _ h.2
    simp only [he x (AllIn.seed h.1)]
    refine ⟨⟨h0.1, h1.1⟩, ?_⟩
    by_cases ha : a (G (id i) x (w i)) <;>
      simp only [choose, he x (AllIn.seed h.1), ha, ↓reduceIte]
    · exact h1.2
    · exact h0.2

private theorem simRun_patch (h : P.Realizes π z K) (hinv : ∀ i, (K i).Invariant π)
    (hD : ∀ i, Measurable (Function.uncurry (D i)))
    (hl : ∀ i, ∀ᵐ y ∂π, (M.toSamplerData.proposal.prod unitDraw).map (D i y) = K i y)
    (hB : ∀ᵐ x ∂π, x ∈ B) (n : ℕ) :
    ∃ G : Fin M.T → E → Point d × ℝ → E,
      (∀ i, Measurable (Function.uncurry (G i))) ∧
      (∀ i y, (M.toSamplerData.proposal.prod unitDraw).map (G i y) = K i y) ∧
      ∀ᵐ ζ ∂P.targetLaw n, P.simSequence D n ζ = P.simSequence G n ζ ∧
        ∀ k j, P.simLive D n ζ k j ∈ B ∧
          AllIn B (proposals D id (ζ.2 k).2.2) (P.simLive D n ζ k j) := by
  classical
  obtain ⟨A,ha,hm,hs⟩ := (hB.and (ae_all_iff.mpr hl)).exists_measurable_mem
  let G := fun i x => if x ∈ A then D i x else P.draw i x
  have he : ∀ x ∈ A, ∀ i, D i x = G i x := fun x hx i => (ite_eq_left hx).symm
  have hg : ∀ i, Measurable (Function.uncurry (G i)) := by
    intro i
    change Measurable (fun p : E × (Point d × ℝ) => G i p.1 p.2)
    simp only [G, ite_apply]
    exact Measurable.ite (hm.preimage measurable_fst) (hD i) (P.measurable_draw i)
  have hl' : ∀ i y, (M.toSamplerData.proposal.prod unitDraw).map (G i y) = K i y := by
    intro i y
    by_cases hy : y ∈ A
    · rw [← he y hy]
      exact (hs _ hy).2 i
    · simp only [G, ite_eq_right hy, h.2.2]
  refine ⟨G,hg,hl',?_⟩
  filter_upwards [P.simRun_in h hinv hg hl' ha n] with ζ hz
  have live_eq (k : ℕ) : P.simLive D n ζ k = P.simLive G n ζ k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      let X := P.simLive G n ζ k
      let e := ζ.2 k
      let i := P.victim X e.1
      have hb : P.simEventBirth D X e i = P.simEventBirth G X e i := by
        let w : Fin M.T → Point d × ℝ := e.2.2
        let j := i.succAbove e.2.1
        change P.simWalk D (P.likelihood (X i)) (X j) w =
          P.simWalk G (P.likelihood (X i)) (X j) w
        rw [P.simWalk_fold D, P.simWalk_fold G]
        exact (proposals_congr he w _ (X j) (hz k j).2).2
      rw [simLive, simLive, ih]
      exact congrArg (Function.update X i) hb
  refine ⟨by funext k; simp only [simSequence, live_eq], fun k j => ?_⟩
  rw [live_eq]
  exact ⟨(hs _ (hz k j).1).1,
    (proposals_congr he (ζ.2 k).2.2 (fun _ => True) _ (hz k j).2).1.mono
      (fun _ hx => (hs _ hx).1)⟩

/-- One full-measure event covers every cloud and every proposed destination
even if the draw law is specified only almost everywhere in the seed. -/
theorem simRun_in_ae (h : P.Realizes π z K) (hinv : ∀ i, (K i).Invariant π)
    (hD : ∀ i, Measurable (Function.uncurry (D i)))
    (hl : ∀ i, ∀ᵐ y ∂π, (M.toSamplerData.proposal.prod unitDraw).map (D i y) = K i y)
    (hB : ∀ᵐ x ∂π, x ∈ B) (n : ℕ) :
    ∀ᵐ ζ ∂P.targetLaw n, ∀ k j, P.simLive D n ζ k j ∈ B ∧
      AllIn B (proposals D id (ζ.2 k).2.2) (P.simLive D n ζ k j) := by
  obtain ⟨_,_,_,ha⟩ := P.simRun_patch h hinv hD hl hB n
  exact ha.mono (fun _ hζ => hζ.2)

/-- Almost-everywhere implementation of each invariant transition
suffices for the law of the entire labelled sequence. -/
theorem simSequence_law_eq_ae (h : P.Realizes π z K) (hinv : ∀ i, (K i).Invariant π)
    (hD : ∀ i, Measurable (Function.uncurry (D i)))
    (hl : ∀ i, ∀ᵐ y ∂π, (M.toSamplerData.proposal.prod unitDraw).map (D i y) = K i y)
    (n : ℕ) :
    (P.targetLaw n).map (P.simSequence D n) =
      (P.targetLaw n).map (P.simSequence P.draw n) := by
  obtain ⟨G,hg,hl',ha⟩ := P.simRun_patch h hinv hD hl
    (ae_of_all π (fun x => mem_univ x)) n
  exact (Measure.map_congr (ha.mono fun _ hζ => hζ.1)).trans (P.simSequence_law_eq h hg hl' n)

end ParticleReview.Conull.Presentation
