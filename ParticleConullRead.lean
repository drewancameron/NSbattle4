module

public import ParticleConullReports
public import ParticleConullSequence

/-! # Reading reports from a labelled trajectory

A birth is the post-event occupant of the victim slot, even on a fully
rejected event. The order code fixes the slot in the presence of ties.
The same readout works for every implementation of the draws. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
open NestedSampling.RankPresentation (Sequence)
namespace ParticleReview.Conull.Presentation
variable {d : ℕ} {M : Model d} {S : RefreshSchedule M} {E : Type*}
    [MeasurableSpace E] (P : Presentation S E) {H : ℝ}

def traceLive (n : ℕ) (ζ : Sequence E n) (k : ℕ) := (ζ k).1

theorem measurable_traceLive (n k : ℕ) : Measurable (fun ζ => traceLive (E := E) n ζ k) :=
  (measurable_pi_apply k).fst

def traceSlot (n : ℕ) (ζ : Sequence E n) (j k : ℕ) : E :=
  (ζ k).1 (P.victim (ζ (j-1)).1 (ζ (j-1)).2.1)

theorem measurable_traceSlot (n j k : ℕ) : Measurable (fun ζ => P.traceSlot n ζ j k) := by
  have hi := (P.measurable_victim n).comp
    ((measurable_traceLive n (j-1)).prodMk (measurable_pi_apply (j-1)).snd.fst)
  exact (measurable_from_prod_countable_left (f := fun q : (Label n → E) × Label n =>
    q.1 q.2) measurable_pi_apply).comp ((measurable_traceLive n k).prodMk hi)

def traceBirth (n : ℕ) (ζ : Sequence E n) (j : ℕ) : E := P.traceSlot n ζ j (j-1+1)

def traceDeleted (n : ℕ) (ζ : Sequence E n) (j : ℕ) : E := P.traceSlot n ζ j (j-1)

theorem measurable_traceBirth (n j : ℕ) : Measurable (fun ζ => P.traceBirth n ζ j) :=
  P.measurable_traceSlot n j _

theorem measurable_traceDeleted (n j : ℕ) : Measurable (fun ζ => P.traceDeleted n ζ j) :=
  P.measurable_traceSlot n j _

def traceRecordAt (n : ℕ) (ζ : Sequence E n) (t : ℝ) (f : E → ℝ) : ℝ :=
  birthInterpolation n ((∑ i, f ((ζ 0).1 i)) / population n)
    (fun j => f (P.traceBirth n ζ j)) t

theorem measurable_traceRecordAt (n : ℕ) (t : ℝ) {f : E → ℝ} (hf : Measurable f) :
    Measurable (fun ζ => P.traceRecordAt n ζ t f) := by
  have h0 : Measurable (fun ζ : Sequence E n => (∑ i, f ((ζ 0).1 i)) / population n) :=
    (Finset.measurable_fun_sum _ fun i _ =>
      hf.comp ((measurable_pi_apply i).comp (measurable_pi_apply 0).fst)).div_const _
  have hb (j) := hf.comp (P.measurable_traceBirth n j)
  have hs := h0.add ((Finset.measurable_fun_sum (Finset.range (completed n t))
    (fun j _ => hb (j+1))).div_const (population n))
  by_cases h : population n * t - completed n t = 0
  · simp only [traceRecordAt, birthInterpolation, ite_eq_left h]
    exact hs
  · simp only [traceRecordAt, birthInterpolation, ite_eq_right h]
    exact hs.add (((hb _).const_mul _).div_const _)

def traceLiveMean (n : ℕ) (ζ : Sequence E n) (k : ℕ) (g : E → ℝ) : ℝ :=
  (∑ i, g (traceLive n ζ k i)) / population n

def traceCurrentMass (n : ℕ) (ζ : Sequence E n) (k : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => P.rank (traceLive n ζ k i))

def traceHit (H b : ℝ) (n : ℕ) (ζ : Sequence E n) : ℕ :=
  ((Finset.range (completed n H)).filter (fun j => r b ≤ P.traceCurrentMass n ζ j)).card

def traceHitValue (H b : ℝ) (g : E → ℝ) (i : Fin 4) (n : ℕ) (ζ : Sequence E n) : ℝ :=
  let j := P.traceHit H b n ζ
  let p := (1 - 1 / population n)^j
  let l := traceLiveMean n ζ j g
  if i = 0 then j / population n else if i = 1 then p else if i = 2 then l else p * l

/-- The exact completed total at floor(Nt), with its post-replacement mean. -/
def traceTotalAt (t : ℝ) (g : E → ℝ) (n : ℕ) (ζ : Sequence E n) : ℝ :=
  let k := completed n t
  (∑ i ∈ Finset.range k, eventWeight n (i+1) * g (P.traceDeleted n ζ (i+1))) +
    remainingWeight n k * traceLiveMean n ζ k g

theorem measurable_traceLiveMean (n k : ℕ) {g : E → ℝ} (hg : Measurable g) :
    Measurable (fun ζ => traceLiveMean n ζ k g) :=
  (Finset.measurable_fun_sum _ fun i _ =>
    hg.comp ((measurable_pi_apply i).comp (measurable_traceLive n k))).div_const _

theorem measurable_traceCurrentMass (n k : ℕ) :
    Measurable (fun ζ => P.traceCurrentMass n ζ k) := by
  let f (i : Label n) (ζ : Sequence E n) := P.rank (traceLive n ζ k i)
  have hf (i : Label n) : Measurable (f i) :=
    P.measurable_rank.comp ((measurable_pi_apply i).comp (measurable_traceLive n k))
  convert Finset.measurable_sup' Finset.univ_nonempty (fun i _ => hf i) using 1
  ext ζ
  exact (Finset.sup'_apply Finset.univ_nonempty f ζ).symm

theorem measurable_traceHit (H b : ℝ) (n : ℕ) : Measurable (P.traceHit H b n) := by
  have he : P.traceHit H b n = fun ζ => ∑ j ∈ Finset.range (completed n H),
      if r b ≤ P.traceCurrentMass n ζ j then 1 else 0 := by
    funext ζ
    simp [traceHit]
  rw [he]
  exact Finset.measurable_fun_sum _ fun j _ => Measurable.ite
    (measurableSet_le measurable_const (P.measurable_traceCurrentMass n j))
    measurable_const measurable_const

theorem measurable_traceHitValue (H b : ℝ) {g : E → ℝ} (hg : Measurable g)
    (i : Fin 4) (n : ℕ) : Measurable (P.traceHitValue H b g i n) := by
  have hj := P.measurable_traceHit H b n
  have hp := (measurable_of_countable (fun j : ℕ => (1 - 1 / population n)^j)).comp hj
  have hl := (measurable_from_prod_countable_left
    (f := fun q : Sequence E n × ℕ => traceLiveMean n q.1 q.2 g)
    (fun k => measurable_traceLiveMean n k hg)).comp (measurable_id.prodMk hj)
  change Measurable (fun ζ => P.traceHitValue H b g i n ζ)
  dsimp only [traceHitValue]
  split_ifs
  · exact ((measurable_of_countable (fun j : ℕ => (j:ℝ))).comp hj).div_const _
  · exact hp
  · exact hl
  · exact hp.mul hl

theorem measurable_traceTotalAt (t : ℝ) {g : E → ℝ} (hg : Measurable g)
    (n : ℕ) : Measurable (P.traceTotalAt t g n) :=
  (Finset.measurable_fun_sum _ fun i _ => (hg.comp
    (P.measurable_traceDeleted n (i+1))).const_mul _).add
      ((measurable_traceLiveMean n _ hg).const_mul _)

def traceStatistic (q : TargetReport E H) (n : ℕ)
    (ζ : Sequence E n) : ℝ :=
  match q.kind with
  | .record => P.traceRecordAt n ζ q.time q.mark
  | .threshold i => P.traceHitValue H q.time q.mark i n ζ
  | .total => P.traceTotalAt q.time q.mark n ζ

theorem measurable_traceStatistic (q : TargetReport E H) (n : ℕ) :
    Measurable (traceStatistic P q n) := by
  change Measurable (fun ζ => traceStatistic P q n ζ)
  unfold traceStatistic
  cases q.kind with
  | record => exact P.measurable_traceRecordAt n _ q.measurable
  | threshold i => exact P.measurable_traceHitValue _ _ q.measurable i n
  | total => exact P.measurable_traceTotalAt _ q.measurable n

theorem traceBirth_draw (n : ℕ) (ζ : TargetNoise M E n) (j : ℕ) :
    P.traceBirth n (P.simSequence P.draw n ζ) j = P.targetBirth n ζ j := by
  simp only [traceBirth, traceSlot, simSequence, P.simLive_draw, targetBirth]
  rw [targetLive, Function.update_self]

theorem traceStatistic_draw (q : TargetReport E H) (n : ℕ) (ζ : TargetNoise M E n) :
    P.traceStatistic q n (P.simSequence P.draw n ζ) = P.targetStatistic q n ζ := by
  unfold traceStatistic targetStatistic
  cases q.kind with
  | record =>
    simp only [traceRecordAt, targetRecordAt, P.traceBirth_draw]
    rfl
  | threshold i =>
    simp only [traceHitValue, targetHitValue, traceHit, targetHit, traceCurrentMass,
      targetCurrentMass, traceLiveMean, traceLive, simSequence, P.simLive_draw, targetLiveMean]
    rfl
  | total =>
    simp only [traceTotalAt, targetTotalAt, traceLiveMean, traceLive, traceDeleted,
      traceSlot, targetLiveMean, targetDeleted, simSequence, P.simLive_draw]

end ParticleReview.Conull.Presentation
