module

public import ParticlePlateauSequence
public import ParticlePlateauWalk
public import ParticleTargetRows

/-! # Exact agreement of target sequences and completed totals

Use the common ordered list of attempted kernels to compare the two walks
at every seed. The resulting equality of sequence laws carries all signed
marked totals jointly, including the post-event live remainder. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory ParticleReview
namespace NestedSampling.RankPresentation
variable {d a : ℕ} {M : Model d} {S S' : RefreshSchedule M} {E : Type*} [MeasurableSpace E]
  (P : RankPresentation S E) (P' : RankPresentation S' E)
  {π : Measure E} {L : E → ℝ} {K : Fin M.T → Kernel E E}

/-- Any two realizations of the same target have the same labelled trajectory
law. The entire cloud, order code and seed index are included at each event. -/
theorem targetSequence_law_of_realizes (h : P.Realizes π L K) (h' : P'.Realizes π L K) (n : ℕ) :
    (P.targetLaw n).map (P.targetSequence n) =
      (P'.targetLaw n).map (P'.targetSequence n) :=
  P.targetSequence_law_eq P' (h.1.trans h'.1.symm) (h.2.1.trans h'.2.1.symm)
    (P.map_walk_eq P' h h') n

private def readTotal (H : ℝ) (g : E → ℝ) (n : ℕ) (x : Sequence E n) : ℝ :=
  let k := completed n H
  (∑ j ∈ Finset.range k, eventWeight n (j+1) * g ((x j).1 (P.victim (x j).1 (x j).2.1))) +
    remainingWeight n k * ((∑ i, g ((x k).1 i)) / population n)

private theorem measurable_readTotal (H : ℝ) {g : E → ℝ} (hg : Measurable g) (n : ℕ) :
    Measurable (P.readTotal H g n) := by
  have hX (j : ℕ) : Measurable (fun x : Sequence E n => (x j).1) :=
    (measurable_pi_apply j).fst
  have hd (j : ℕ) : Measurable (fun x : Sequence E n => (x j).1 (P.victim (x j).1 (x j).2.1)) :=
    (measurable_from_prod_countable_left (f := fun z : (Label n → E) × Label n => z.1 z.2)
      measurable_pi_apply).comp ((hX j).prodMk ((P.measurable_victim n).comp
        ((hX j).prodMk (measurable_pi_apply j).snd.fst)))
  exact (Finset.measurable_fun_sum _ fun j _ => (hg.comp (hd j)).const_mul _).add
    (((Finset.measurable_fun_sum _ fun i _ => hg.comp ((measurable_pi_apply i).comp (hX _))).div_const _).const_mul _)

/-- Exact joint equality at every row. No boundedness of the marks or
reversibility of the implementing smooth schedules is needed. -/
theorem targetTotalAt_law_of_realizes (h : P.Realizes π L K) (h' : P'.Realizes π L K)
    (H : ℝ) (f : Fin a → E → ℝ) (hf : ∀ i, Measurable (f i)) (n : ℕ) :
    (P.targetLaw n).map (fun ζ i => P.targetTotalAt H (f i) n ζ) =
      (P'.targetLaw n).map (fun ζ i => P'.targetTotalAt H (f i) n ζ) := by
  have hm (S : RefreshSchedule M) (Q : RankPresentation S E) :
      Measurable (fun x i => Q.readTotal H (f i) n x) :=
    Measurable.of_eval fun i => Q.measurable_readTotal H (hf i) n
  change (P.targetLaw n).map ((fun x i => P.readTotal H (f i) n x) ∘ P.targetSequence n) =
    (P'.targetLaw n).map ((fun x i => P'.readTotal H (f i) n x) ∘ P'.targetSequence n)
  rw [← Measure.map_map (hm S P) (P.measurable_targetSequence n),
    ← Measure.map_map (hm S' P') (P'.measurable_targetSequence n),
    P.targetSequence_law_of_realizes P' h h']
  congr 1
  funext x i
  simp only [readTotal, victim, h.2.1, h'.2.1]

end NestedSampling.RankPresentation
