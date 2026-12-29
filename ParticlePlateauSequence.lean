module

public import RankNativeRows
import ConditionalBirth

/-! # Uniqueness of the labelled sequence law

Keep each cloud immediately before the corresponding event, together with
the permutation code and survivor index used at that event. Equality of the
walk laws at each level and seed suffices, with no reversibility condition.
-/

@[expose] public section
noncomputable section
open MeasureTheory
namespace NestedSampling.RankPresentation

private theorem past_map {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [Inhabited B] (μ : Measure A) [IsProbabilityMeasure μ]
    (ν : Measure B) [IsProbabilityMeasure ν] (k : ℕ)
    {f : A × (ℕ → B) → C} (hf : Measurable f)
    (hp : ∀ x y, x.1 = y.1 → (∀ j < k, x.2 j = y.2 j) → f x = f y) :
    let ρ := μ.prod (Measure.infinitePi fun _ : ℕ => ν)
    ρ.map (fun x => (f x, x.2 k)) = (ρ.map f).prod ν := by
  let π := Measure.pi fun _ : Fin k => ν
  have hsplit : MeasurePreserving (fun w : ℕ → B => ((fun j : Fin k => w j.val), w k))
      (Measure.infinitePi fun _ : ℕ => ν) (π.prod ν) := by
    have h := Measure.measurePreserving_swap.comp ((measurePreserving_piFinSuccAbove
      (fun _ : Fin (k+1) => ν) (Fin.last k)).comp (prefix_preserving ν (k+1)))
    convert h using 1
    funext w
    change ((fun j : Fin k => w j.val), w k) =
      ((fun j : Fin k => w ((Fin.last k).succAbove j).val), w k)
    simp
  have hblock := (measurePreserving_prodAssoc μ π ν).symm.comp
    ((MeasurePreserving.id μ).prod hsplit)
  let g := fun y : A × (Fin k → B) =>
    f (y.1, fun j => if hj : j < k then y.2 ⟨j,hj⟩ else default)
  have hg : Measurable g := by
    apply hf.comp
    apply measurable_fst.prodMk
    apply Measurable.of_eval
    intro j
    by_cases hj : j < k <;> simp only [hj, dite_true, dite_false] <;> fun_prop
  have he (x : A × (ℕ → B)) : g (x.1,fun j => x.2 j.val) = f x :=
    hp _ _ rfl (fun j hj => by simp [hj])
  have hgp : MeasurePreserving g (μ.prod π) ((μ.prod π).map g) := ⟨hg, rfl⟩
  have h1 := hgp.comp ((MeasurePreserving.id μ).prod (prefix_preserving ν k))
  have h2 := (hgp.prod (MeasurePreserving.id ν)).comp hblock
  intro ρ
  have hmap : ρ.map f = (μ.prod π).map g := by
    convert h1.map_eq using 2
    exact funext (fun x => (he x).symm)
  rw [hmap]
  convert h2.map_eq using 2
  exact funext (fun x => Prod.ext (he x).symm rfl)

private theorem map_prod_eq {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μ : Measure A) (ν : Measure B) [SFinite ν]
    {f g : A × B → C} (hf : Measurable f) (hg : Measurable g)
    (he : ∀ a, ν.map (fun b => f (a,b)) = ν.map (fun b => g (a,b))) :
    (μ.prod ν).map f = (μ.prod ν).map g := by
  ext s hs
  rw [Measure.map_apply hf hs, Measure.map_apply hg hs, Measure.prod_apply (hf hs),
    Measure.prod_apply (hg hs)]
  apply lintegral_congr
  intro a
  have h := congrArg (fun ρ : Measure C => ρ s) (he a)
  have hfa : Measurable (fun b => f (a,b)) := hf.comp (measurable_const.prodMk measurable_id)
  have hga : Measurable (fun b => g (a,b)) := hg.comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply hfa hs, Measure.map_apply hga hs] at h
  exact h

variable {d : ℕ} {M : Model d} {S S' : RefreshSchedule M} {E : Type*}
  [MeasurableSpace E] (P : RankPresentation S E)

abbrev Sequence (E : Type*) (n : ℕ) :=
  ℕ → (Label n → E) × OrderCode n × Fin (n+1)

/-- Entry k contains the cloud after k deaths and the two label draws for death k+1. -/
def targetSequence (n : ℕ) (ζ : TargetNoise M E n) : Sequence E n :=
  fun k => (P.targetLive n ζ k, (ζ.2 k).1, (ζ.2 k).2.1)

theorem measurable_targetSequence (n : ℕ) : Measurable (P.targetSequence n) :=
  Measurable.of_eval fun k => (P.measurable_targetLive n k).prodMk
    (measurable_snd.eval.fst.prodMk measurable_snd.eval.snd.fst)

/-- Fill the unused tail with the current cloud and fixed label codes. -/
private def logTo (n k : ℕ) (ζ : TargetNoise M E n) : Sequence E n :=
  fun j => if j < k then P.targetSequence n ζ j else (P.targetLive n ζ k, 0, 0)

private theorem measurable_logTo (n k : ℕ) : Measurable (P.logTo n k) := by
  apply Measurable.of_eval
  intro j
  by_cases hj : j < k
  · simp only [logTo, ite_eq_left hj]
    exact (P.measurable_targetSequence n).eval
  · simp only [logTo, ite_eq_right hj]
    exact (P.measurable_targetLive n k).prodMk measurable_const

private theorem logTo_past (n k : ℕ) (x y : TargetNoise M E n)
    (h : x.1 = y.1) (he : ∀ j < k, x.2 j = y.2 j) : P.logTo n k x = P.logTo n k y := by
  have hl (j : ℕ) (hj : j ≤ k) : P.targetLive n x j = P.targetLive n y j := by
    induction j with
    | zero => exact h
    | succ j ih => simp only [targetLive, ih (by omega), he j hj]
  funext j
  by_cases hj : j < k
  · simp only [logTo, ite_eq_left hj, targetSequence, hl j hj.le, he j hj]
  · simp only [logTo, ite_eq_right hj, hl k le_rfl]

private def appendEvent {n : ℕ} (k : ℕ) (a : Sequence E n) (o : OrderCode n)
    (u : Fin (n+1)) (i : Label n) (y : E) : Sequence E n :=
  fun j => if j < k then a j else if j = k then ((a k).1, o, u)
    else (Function.update (a k).1 i y, 0, 0)

private theorem measurable_appendEvent {n : ℕ} {A : Type*} [MeasurableSpace A]
    (k : ℕ) {a : A → Sequence E n} {o : A → OrderCode n} {u : A → Fin (n+1)}
    {i : A → Label n} {y : A → E} (ha : Measurable a) (ho : Measurable o)
    (hu : Measurable u) (hi : Measurable i) (hy : Measurable y) :
    Measurable (fun z => appendEvent k (a z) (o z) (u z) (i z) (y z)) := by
  apply Measurable.of_eval
  intro j
  by_cases hj : j < k
  · simp only [appendEvent, ite_eq_left hj]
    exact ha.eval
  simp only [appendEvent, ite_eq_right hj]
  by_cases he : j = k
  · simp only [ite_eq_left he]
    exact ha.eval.fst.prodMk (ho.prodMk hu)
  simp only [ite_eq_right he]
  apply Measurable.prodMk _ measurable_const
  apply Measurable.of_eval
  intro b
  simp only [Function.update_apply]
  exact Measurable.ite (measurableSet_eq_fun measurable_const hi) hy ha.eval.fst.eval

private def advance (n k : ℕ) (z : Sequence E n × EventNoise M.toSamplerData n) :
    Sequence E n :=
  let X := (z.1 k).1
  let i := P.victim X z.2.1
  appendEvent k z.1 z.2.1 z.2.2.1 i (P.eventBirth X z.2 i)

private theorem measurable_advance (n k : ℕ) : Measurable (P.advance n k) := by
  have hX : Measurable (fun z : Sequence E n × EventNoise M.toSamplerData n => (z.1 k).1) :=
    measurable_fst.eval.fst
  have hi := (P.measurable_victim n).comp (hX.prodMk measurable_snd.fst)
  exact measurable_appendEvent k measurable_fst measurable_snd.fst measurable_snd.snd.fst hi
    (P.measurable_eventBirth hX measurable_snd hi)

private theorem logTo_succ (n k : ℕ) :
    (P.targetLaw n).map (P.logTo n (k+1)) =
      (((P.targetLaw n).map (P.logTo n k)).prod (eventLaw M.toSamplerData n)).map
        (P.advance n k) := by
  have hp := past_map (Measure.pi fun _ : Label n => P.prior) (eventLaw M.toSamplerData n)
    k (P.measurable_logTo n k) (P.logTo_past n k)
  unfold targetLaw
  rw [← hp, Measure.map_map (P.measurable_advance n k)
    ((P.measurable_logTo n k).prodMk measurable_snd.eval)]
  congr 1
  funext ζ j
  rcases lt_trichotomy j k with hj | rfl | hj
  · simp only [Function.comp_apply, logTo, advance, appendEvent, ite_eq_left hj,
      ite_eq_left (Nat.lt_succ_of_lt hj)]
  · simp [logTo, advance, appendEvent, targetSequence]
  · simp only [Function.comp_apply, logTo, advance, appendEvent,
      ite_eq_right (not_lt.mpr (Nat.succ_le_of_lt hj)),
      ite_eq_right (not_lt.mpr hj.le), ite_eq_right (ne_of_gt hj), ite_eq_right (lt_irrefl k), targetLive]

variable (P' : RankPresentation S' E)

private theorem victim_congr_likelihood (hL : P.likelihood = P'.likelihood)
    {n : ℕ} (X : Label n → E) (o : OrderCode n) : P.victim X o = P'.victim X o := by
  unfold victim
  simp only [hL]

private theorem advance_law_eq (hL : P.likelihood = P'.likelihood)
    (hw : ∀ (level : ℝ) (x : E),
      (Measure.pi fun _ : Fin M.T => M.toSamplerData.proposal.prod unitDraw).map
        (P.walk level x) =
      (Measure.pi fun _ : Fin M.T => M.toSamplerData.proposal.prod unitDraw).map
        (P'.walk level x))
    (n k : ℕ) (a : Sequence E n) :
    (eventLaw M.toSamplerData n).map (fun e => P.advance n k (a,e)) =
      (eventLaw M.toSamplerData n).map (fun e => P'.advance n k (a,e)) := by
  have hm (S : RefreshSchedule M) (Q : RankPresentation S E) :
      Measurable (fun e => Q.advance n k (a,e)) :=
    (Q.measurable_advance n k).comp (measurable_const.prodMk measurable_id)
  apply map_prod_eq _ _ (hm S P) (hm S' P')
  intro o
  have hmo (S : RefreshSchedule M) (Q : RankPresentation S E) :
      Measurable (fun e => Q.advance n k (a,o,e)) :=
    (hm S Q).comp (measurable_const.prodMk measurable_id)
  apply map_prod_eq _ _ (hmo S P) (hmo S' P')
  intro u
  let X := (a k).1
  let i := P'.victim X o
  let ℓ := P'.likelihood (X i)
  let x := X (i.succAbove u)
  have hy : Measurable (appendEvent k a o u i) :=
    measurable_appendEvent k measurable_const measurable_const measurable_const
      measurable_const measurable_id
  have hwalk (S : RefreshSchedule M) (Q : RankPresentation S E) :
      Measurable (Q.walk ℓ x) :=
    Q.measurable_walk measurable_const measurable_const measurable_id
  simp only [advance, eventBirth, P.victim_congr_likelihood P' hL, hL]
  change (Measure.pi _).map (appendEvent k a o u i ∘ P.walk ℓ x) =
    (Measure.pi _).map (appendEvent k a o u i ∘ P'.walk ℓ x)
  rw [← Measure.map_map hy (hwalk S P), ← Measure.map_map hy (hwalk S' P')]
  exact congrArg (Measure.map (appendEvent k a o u i)) (hw ℓ x)

/-- The full sequence law is independent of how each walk is realized.
The cloud at k+1 includes the newborn in the victim's slot, even if the
updated cloud equals the old one. The stored codes recover both labels. -/
theorem targetSequence_law_eq (hp : P.prior = P'.prior) (hL : P.likelihood = P'.likelihood)
    (hw : ∀ (level : ℝ) (x : E),
      (Measure.pi fun _ : Fin M.T => M.toSamplerData.proposal.prod unitDraw).map
        (P.walk level x) =
      (Measure.pi fun _ : Fin M.T => M.toSamplerData.proposal.prod unitDraw).map
        (P'.walk level x))
    (n : ℕ) :
    (P.targetLaw n).map (P.targetSequence n) =
      (P'.targetLaw n).map (P'.targetSequence n) := by
  have he (k : ℕ) : (P.targetLaw n).map (P.logTo n k) = (P'.targetLaw n).map (P'.logTo n k) := by
    induction k with
    | zero =>
      rw [targetLaw, targetLaw, hp]
      rfl
    | succ k ih =>
      rw [P.logTo_succ, P'.logTo_succ, ih]
      exact map_prod_eq _ _ (P.measurable_advance n k) (P'.measurable_advance n k)
        (P.advance_law_eq P' hL hw n k)
  let F := fun s : Finset ℕ =>
    ((P.targetLaw n).map (P.targetSequence n)).map (s.restrict (π := fun _ => _))
  refine IsProjectiveLimit.unique (P := F) (fun _ => rfl) ?_
  intro s
  obtain ⟨k,hk⟩ := s.exists_nat_subset_range
  have hrest (S : RefreshSchedule M) (Q : RankPresentation S E) :
      ((Q.targetLaw n).map (Q.targetSequence n)).map (s.restrict (π := fun _ =>
        (Label n → E) × OrderCode n × Fin (n+1))) =
      ((Q.targetLaw n).map (Q.logTo n k)).map s.restrict := by
    rw [Measure.map_map s.measurable_restrict (Q.measurable_targetSequence n),
      Measure.map_map s.measurable_restrict (Q.measurable_logTo n k)]
    congr 1
    funext ζ j
    exact (ite_eq_left (Finset.mem_range.mp (hk j.property))).symm
  exact (hrest S' P').trans (by rw [← he k]; exact (hrest S P).symm)

end NestedSampling.RankPresentation
