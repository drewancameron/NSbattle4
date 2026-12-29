module

public import ParticleRandomRankRunBlock
import all ParticlePlateauSequence

/-! # Every label and proposal along a target run

Initialize from the target prior. At each completed index, condition on
the whole current cloud before drawing the next independent event block.
A countable intersection gives one event for the entire trajectory. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
namespace ParticleReview

namespace RandomRank
variable {E : Type*} {B : Set E}

open Classical in
def choose (accept : E → Prop) (x : E) (f : E → E) : E :=
  if accept (f x) then f x else x

theorem AllIn.after (accept : E → Prop) {l r : List (E → E)} {x : E}
    (h : AllIn B (l ++ r) x) : AllIn B r (l.foldl (choose accept) x) := by
  induction l generalizing x with
  | nil => exact h
  | cons f l ih =>
    rw [List.foldl_cons, choose]
    split
    · exact ih h.2
    · exact ih h.1

/-- Every proposed point lies in B, even when its strict test fails. -/
theorem AllIn.candidate (accept : E → Prop) {l r : List (E → E)} {f : E → E} {x : E}
    (h : AllIn B (l ++ f :: r) x) : f (l.foldl (choose accept) x) ∈ B :=
  AllIn.seed (AllIn.after accept h).2

end RandomRank

open RandomRank
namespace Conull.Presentation
variable {d n : ℕ} {M : Model d} {S : RefreshSchedule M} {E : Type*} [MeasurableSpace E]
  (P : Presentation S E) {D : Fin M.T → E → Point d × ℝ → E}
  {π : Measure E} {z : E → ℝ} {K : Fin M.T → Kernel E E} {B : Set E}

theorem simWalk_fold (D : Fin M.T → E → Point d × ℝ → E) (a : ℝ)
    (x : E) (w : Fin M.T → Point d × ℝ) :
    P.simWalk D a x w =
      (proposals D id w).foldl (choose (fun y => a < P.likelihood y)) x := by
  simp only [simWalk, proposals, List.foldl_map, choose, simStep, id_eq]

private theorem simLive_past (D : Fin M.T → E → Point d × ℝ → E) (n k : ℕ)
    (x y : TargetNoise M E n) (h : x.1 = y.1) (he : ∀ j < k, x.2 j = y.2 j) :
    P.simLive D n x k = P.simLive D n y k := by
  induction k with
  | zero => exact h
  | succ k ih =>
    simp only [simLive, ih (fun j hj => he j (Nat.lt_succ_of_lt hj)), he k k.lt_succ_self]

private theorem simLive_next (hD : ∀ i, Measurable (Function.uncurry (D i)))
    (hl : ∀ i y, (M.toSamplerData.proposal.prod unitDraw).map (D i y) = K i y)
    (hm : MeasurableSet B) (hs : Stable K B) (n k : ℕ) :
    ∀ᵐ ζ ∂P.targetLaw n, ∀ j, P.simLive D n ζ k j ∈ B →
      AllIn B (proposals D id (ζ.2 k).2.2) (P.simLive D n ζ k j) := by
  let Z := (Label n → E) × EventNoise M.toSamplerData n
  let good (p : Z) := ∀ j, p.1 j ∈ B → AllIn B (proposals D id p.2.2.2) (p.1 j)
  have hgood : MeasurableSet {p | good p} := by
    unfold good
    rw [ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    have hx : Measurable (fun p : Z => p.1 j) := measurable_fst.eval
    exact (hm.preimage hx).imp
      (measurableSet_allIn hD hm id hx measurable_snd.snd.snd)
  have hf : Measurable (fun ζ : TargetNoise M E n => (P.simLive D n ζ k, ζ.2 k)) :=
    (P.measurable_simLive hD n k).prodMk measurable_snd.eval
  have hprod := RankPresentation.past_map (Measure.pi fun _ : Label n => P.prior)
    (eventLaw M.toSamplerData n) k (P.measurable_simLive hD n k) (P.simLive_past D n k)
  refine ae_of_ae_map (p := good) hf.aemeasurable ?_
  rw [targetLaw, hprod, Measure.ae_prod_iff_ae_ae hgood]
  apply ae_of_all
  intro X
  apply ae_all_iff.mpr
  intro j
  by_cases hj : X j ∈ B
  · have hp : MeasurePreserving (fun e : EventNoise M.toSamplerData n => e.2.2)
        (eventLaw M.toSamplerData n)
        (Measure.pi fun _ : Fin M.T => M.toSamplerData.proposal.prod unitDraw) :=
      (measurePreserving_snd (μ := uniformFinite (Fin (n+1)))
        (ν := Measure.pi fun _ : Fin M.T => M.toSamplerData.proposal.prod unitDraw)).comp
        (measurePreserving_snd (μ := uniformFinite (OrderCode n))
          (ν := (uniformFinite (Fin (n+1))).prod
            (Measure.pi fun _ : Fin M.T => M.toSamplerData.proposal.prod unitDraw)))
    filter_upwards [hp.quasiMeasurePreserving.ae (allIn_block hD hm hs hl hj)] with e he
    exact fun _ => he
  · exact ae_of_all _ fun _ h => (hj h).elim

/-- Simultaneous over all completed indices and all labels, with a single
event covering every accept/reject branch of each fresh block. -/
theorem simRun_in (h : P.Realizes π z K) (hinv : ∀ i, (K i).Invariant π)
    (hD : ∀ i, Measurable (Function.uncurry (D i)))
    (hl : ∀ i y, (M.toSamplerData.proposal.prod unitDraw).map (D i y) = K i y)
    (hB : ∀ᵐ x ∂π, x ∈ B) (n : ℕ) :
    ∀ᵐ ζ ∂P.targetLaw n, ∀ k j, P.simLive D n ζ k j ∈ B ∧
      AllIn B (proposals D id (ζ.2 k).2.2) (P.simLive D n ζ k j) := by
  obtain ⟨A,hm,ha,hab,hs⟩ := Conull.exists_stable K hinv hB
  rw [← h.1] at ha
  have h0 : ∀ᵐ ζ ∂P.targetLaw n, ∀ j, ζ.1 j ∈ A := by
    apply ae_all_iff.mpr
    intro j
    have hp : MeasurePreserving (fun ζ : TargetNoise M E n => ζ.1 j) (P.targetLaw n) P.prior :=
      (measurePreserving_eval (fun _ : Label n => P.prior) j).comp measurePreserving_fst
    exact hp.quasiMeasurePreserving.ae ha
  filter_upwards [h0, ae_all_iff.mpr (P.simLive_next hD hl hm hs n)] with ζ hζ he
  have hg (k : ℕ) : ∀ j, P.simLive D n ζ k j ∈ A := by
    induction k with
    | zero => exact hζ
    | succ k ih =>
      let X := P.simLive D n ζ k
      let e := ζ.2 k
      let i := P.victim X e.1
      have hb : P.simEventBirth D X e i ∈ A := by
        let w : Fin M.T → Point d × ℝ := e.2.2
        change P.simWalk D (P.likelihood (X i)) (X (i.succAbove e.2.1)) w ∈ A
        rw [P.simWalk_fold D]
        have ht : AllIn A (proposals D id w ++ []) (X (i.succAbove e.2.1)) := by
          rw [List.append_nil]
          exact he k _ (ih _)
        exact (AllIn.after _ ht).seed
      intro j
      rw [simLive, Function.update_apply]
      split
      · exact hb
      · exact ih j
  exact fun k j => ⟨hab _ (hg k j), (he k j (hg k j)).mono (fun _ h => hab _ h)⟩

end Conull.Presentation
end ParticleReview
