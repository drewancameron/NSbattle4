module

public import ParticleConullSequenceWalk
import all ParticlePlateauSequence

/-! # The full labelled sequence has a common law

For each finite prefix expose the current cloud and then append one fresh
event. Given its two label codes the only remaining randomness enters via
the walk law. Equality of all prefixes identifies the countable sequence. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
open NestedSampling.RankPresentation (Sequence past_map map_prod_eq appendEvent
  measurable_appendEvent)
namespace ParticleReview.Conull.Presentation
variable {d : ℕ} {M : Model d} {S : RefreshSchedule M} {E : Type*}
  [MeasurableSpace E] (P : Presentation S E)
  (D : Fin M.T → E → Point d × ℝ → E)

/-- Store k completed events and repeat the current cloud in the unused tail. -/
private def simLogTo (n k : ℕ) (ζ : TargetNoise M E n) : Sequence E n :=
  fun j => if j < k then P.simSequence D n ζ j else (P.simLive D n ζ k, 0, 0)

private theorem simLogTo_past (n k : ℕ) (x y : TargetNoise M E n)
    (h : x.1 = y.1) (he : ∀ j < k, x.2 j = y.2 j) :
    P.simLogTo D n k x = P.simLogTo D n k y := by
  have hl (j : ℕ) (hj : j ≤ k) : P.simLive D n x j = P.simLive D n y j := by
    induction j with
    | zero => exact h
    | succ j ih => simp only [simLive, ih (by omega), he j hj]
  funext j
  by_cases hj : j < k
  · simp only [simLogTo, ite_eq_left hj, simSequence, hl j hj.le, he j hj]
  · simp only [simLogTo, ite_eq_right hj, hl k le_rfl]

private def simAdvance (n k : ℕ) (z : Sequence E n × EventNoise M.toSamplerData n) :
    Sequence E n :=
  let X := (z.1 k).1
  let i := P.victim X z.2.1
  appendEvent k z.1 z.2.1 z.2.2.1 i (P.simEventBirth D X z.2 i)

variable {D}

private theorem measurable_simLogTo (hD : ∀ i, Measurable (Function.uncurry (D i)))
    (n k : ℕ) : Measurable (P.simLogTo D n k) := by
  apply Measurable.of_eval
  intro j
  by_cases hj : j < k
  · simp only [simLogTo, ite_eq_left hj]
    exact (P.measurable_simSequence hD n).eval
  · simp only [simLogTo, ite_eq_right hj]
    exact (P.measurable_simLive hD n k).prodMk measurable_const

private theorem measurable_simAdvance (hD : ∀ i, Measurable (Function.uncurry (D i)))
    (n k : ℕ) : Measurable (P.simAdvance D n k) := by
  have hX : Measurable (fun z : Sequence E n × EventNoise M.toSamplerData n => (z.1 k).1) :=
    measurable_fst.eval.fst
  have hi := (P.measurable_victim n).comp (hX.prodMk measurable_snd.fst)
  exact measurable_appendEvent k measurable_fst measurable_snd.fst measurable_snd.snd.fst hi
    (P.measurable_simEventBirth hD hX measurable_snd hi)

private theorem simLogTo_succ (hD : ∀ i, Measurable (Function.uncurry (D i))) (n k : ℕ) :
    (P.targetLaw n).map (P.simLogTo D n (k+1)) =
      (((P.targetLaw n).map (P.simLogTo D n k)).prod (eventLaw M.toSamplerData n)).map
        (P.simAdvance D n k) := by
  have hp := past_map (Measure.pi fun _ : Label n => P.prior) (eventLaw M.toSamplerData n)
    k (P.measurable_simLogTo hD n k) (P.simLogTo_past D n k)
  unfold targetLaw
  rw [← hp, Measure.map_map (P.measurable_simAdvance hD n k)
    ((P.measurable_simLogTo hD n k).prodMk measurable_snd.eval)]
  congr 1
  funext ζ j
  rcases lt_trichotomy j k with hj | rfl | hj
  · simp only [Function.comp_apply, simLogTo, simAdvance, appendEvent, ite_eq_left hj,
      ite_eq_left (Nat.lt_succ_of_lt hj)]
  · simp [simLogTo, simAdvance, appendEvent, simSequence]
  · simp only [Function.comp_apply, simLogTo, simAdvance, appendEvent,
      ite_eq_right (not_lt.mpr (Nat.succ_le_of_lt hj)), ite_eq_right (not_lt.mpr hj.le),
      ite_eq_right (ne_of_gt hj), ite_eq_right (lt_irrefl k), simLive]

variable {π : Measure E} {z : E → ℝ} {K : Fin M.T → Kernel E E}

private theorem simAdvance_law_eq (h : P.Realizes π z K)
    (hD : ∀ i, Measurable (Function.uncurry (D i)))
    (hl : ∀ i y, (M.toSamplerData.proposal.prod unitDraw).map (D i y) = K i y)
    (n k : ℕ) (a : Sequence E n) :
    (eventLaw M.toSamplerData n).map (fun e => P.simAdvance D n k (a,e)) =
      (eventLaw M.toSamplerData n).map (fun e => P.simAdvance P.draw n k (a,e)) := by
  have hm {F : Fin M.T → E → Point d × ℝ → E}
      (hF : ∀ i, Measurable (Function.uncurry (F i))) :
      Measurable (fun e => P.simAdvance F n k (a,e)) :=
    (P.measurable_simAdvance hF n k).comp (measurable_const.prodMk measurable_id)
  apply map_prod_eq _ _ (hm hD) (hm P.measurable_draw)
  intro o
  have hmo {F : Fin M.T → E → Point d × ℝ → E}
      (hF : ∀ i, Measurable (Function.uncurry (F i))) :
      Measurable (fun e => P.simAdvance F n k (a,o,e)) :=
    (hm hF).comp (measurable_const.prodMk measurable_id)
  apply map_prod_eq _ _ (hmo hD) (hmo P.measurable_draw)
  intro u
  let X := (a k).1
  let i := P.victim X o
  let ℓ := P.likelihood (X i)
  let x := X (i.succAbove u)
  have hy : Measurable (appendEvent k a o u i) :=
    measurable_appendEvent k measurable_const measurable_const measurable_const
      measurable_const measurable_id
  have hw {F : Fin M.T → E → Point d × ℝ → E}
      (hF : ∀ i, Measurable (Function.uncurry (F i))) : Measurable (P.simWalk F ℓ x) :=
    P.measurable_simWalk hF measurable_const measurable_const measurable_id
  change (Measure.pi _).map (appendEvent k a o u i ∘ P.simWalk D ℓ x) =
    (Measure.pi _).map (appendEvent k a o u i ∘ P.simWalk P.draw ℓ x)
  rw [← Measure.map_map hy (hw hD), ← Measure.map_map hy (hw P.measurable_draw)]
  exact congrArg (Measure.map (appendEvent k a o u i)) (P.simWalk_law_eq h hD hl ℓ x)

/-- The law of all labelled clouds and both label codes at every event
is unchanged by any implementation of the same attempted kernels. -/
theorem simSequence_law_eq (h : P.Realizes π z K)
    (hD : ∀ i, Measurable (Function.uncurry (D i)))
    (hl : ∀ i y, (M.toSamplerData.proposal.prod unitDraw).map (D i y) = K i y)
    (n : ℕ) :
    (P.targetLaw n).map (P.simSequence D n) =
      (P.targetLaw n).map (P.simSequence P.draw n) := by
  have he (k : ℕ) : (P.targetLaw n).map (P.simLogTo D n k) =
      (P.targetLaw n).map (P.simLogTo P.draw n k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [P.simLogTo_succ hD, P.simLogTo_succ P.measurable_draw, ih]
      exact map_prod_eq _ _ (P.measurable_simAdvance hD n k)
        (P.measurable_simAdvance P.measurable_draw n k) (P.simAdvance_law_eq h hD hl n k)
  let F := fun s : Finset ℕ =>
    ((P.targetLaw n).map (P.simSequence D n)).map (s.restrict (π := fun _ => _))
  refine IsProjectiveLimit.unique (P := F) (fun _ => rfl) ?_
  intro s
  obtain ⟨k,hk⟩ := s.exists_nat_subset_range
  have hrest {G : Fin M.T → E → Point d × ℝ → E}
      (hG : ∀ i, Measurable (Function.uncurry (G i))) :
      ((P.targetLaw n).map (P.simSequence G n)).map (s.restrict (π := fun _ =>
        (Label n → E) × OrderCode n × Fin (n+1))) =
      ((P.targetLaw n).map (P.simLogTo G n k)).map s.restrict := by
    rw [Measure.map_map s.measurable_restrict (P.measurable_simSequence hG n),
      Measure.map_map s.measurable_restrict (P.measurable_simLogTo hG n k)]
    congr 1
    funext ζ j
    exact (ite_eq_left (Finset.mem_range.mp (hk j.property))).symm
  exact (hrest P.measurable_draw).trans (by rw [← he k]; exact (hrest hD).symm)

end ParticleReview.Conull.Presentation
