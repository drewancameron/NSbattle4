module

public import RankNativeRows
import all ParticlePlateauSequence

/-! # Changing the event simulator along an entire state sequence

The record at time k contains the state before event k and the choices
recorded during that event. The next entry carries its resulting state.
Only the joint law of that next state and the recorded choices must
agree at every state. The two streams can use different noise spaces. -/

@[expose] public section
noncomputable section
open MeasureTheory
open NestedSampling.RankPresentation (past_map)
namespace ParticleReview.Location

variable {X Y U V : Type*}

def pathState (f : ℕ → X → U → X × Y) (ζ : X × (ℕ → U)) : ℕ → X
  | 0 => ζ.1
  | k+1 => (f k (pathState f ζ k) (ζ.2 k)).1

/-- Entry zero includes the initial state. Entry k records the choices
for the transition from state k to state k+1. -/
def path (f : ℕ → X → U → X × Y) (ζ : X × (ℕ → U)) (k : ℕ) : X × Y :=
  (pathState f ζ k,(f k (pathState f ζ k) (ζ.2 k)).2)

variable [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace V]

/-- Condition on a common input before comparing two different sources
of independent randomness. -/
theorem map_prod_eq (π : Measure X) (μ : Measure U) (ν : Measure V) [SFinite μ] [SFinite ν]
    {f : X × U → Y} {g : X × V → Y} (hf : Measurable f) (hg : Measurable g)
    (he : ∀ x, μ.map (fun u => f (x,u)) = ν.map (fun v => g (x,v))) :
    (π.prod μ).map f = (π.prod ν).map g := by
  ext A hA
  rw [Measure.map_apply hf hA,Measure.map_apply hg hA,Measure.prod_apply (hf hA),
    Measure.prod_apply (hg hA)]
  apply lintegral_congr
  intro x
  have h := congrArg (fun ρ : Measure Y => ρ A) (he x)
  have hfx : Measurable (fun u => f (x,u)) := hf.comp measurable_prodMk_left
  have hgx : Measurable (fun v => g (x,v)) := hg.comp measurable_prodMk_left
  rw [Measure.map_apply hfx hA,Measure.map_apply hgx hA] at h
  exact h

variable {f : ℕ → X → U → X × Y} {g : ℕ → X → V → X × Y}

theorem measurable_pathState (hf : ∀ k, Measurable (Function.uncurry (f k))) (k : ℕ) :
    Measurable fun ζ => pathState f ζ k := by
  induction k with
  | zero => exact measurable_fst
  | succ k ih => exact ((hf k).comp (ih.prodMk measurable_snd.eval)).fst

theorem measurable_path (hf : ∀ k, Measurable (Function.uncurry (f k))) :
    Measurable (path f) := by
  refine Measurable.of_eval fun k => ?_
  have h := measurable_pathState hf k
  exact h.prodMk ((hf k).comp (h.prodMk measurable_snd.eval)).snd

/-- Repeat the current state and a fixed filler on the unused tail. -/
private def recordTo (f : ℕ → X → U → X × Y) (y : Y) (k : ℕ)
    (ζ : X × (ℕ → U)) (j : ℕ) : X × Y :=
  if j < k then path f ζ j else (pathState f ζ k,y)

private theorem measurable_recordTo (hf : ∀ k, Measurable (Function.uncurry (f k)))
    (y : Y) (k : ℕ) : Measurable (recordTo f y k) := by
  apply Measurable.of_eval
  intro j
  by_cases hj : j < k
  · simp only [recordTo,ite_eq_left hj]
    exact (measurable_path hf).eval
  simp only [recordTo,ite_eq_right hj]
  exact (measurable_pathState hf k).prodMk measurable_const

omit [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] in
private theorem recordTo_past (y : Y) (k : ℕ) (a b : X × (ℕ → U))
    (h : a.1 = b.1) (he : ∀ j < k, a.2 j = b.2 j) :
    recordTo f y k a = recordTo f y k b := by
  have hl (j : ℕ) (hj : j ≤ k) : pathState f a j = pathState f b j := by
    induction j with
    | zero => exact h
    | succ j ih => simp only [pathState,ih (by omega),he j hj]
  funext j
  by_cases hj : j < k
  · simp only [recordTo,ite_eq_left hj,path,hl j hj.le,he j hj]
  simp only [recordTo,ite_eq_right hj,hl k le_rfl]

private def appendRecord (y : Y) (k : ℕ) (a : ℕ → X × Y) (r : X × Y) (j : ℕ) : X × Y :=
  if j < k then a j else if j = k then ((a k).1,r.2) else (r.1,y)

private theorem measurable_appendRecord {B : Type*} [MeasurableSpace B]
    (y : Y) (k : ℕ) {a : B → ℕ → X × Y} {r : B → X × Y}
    (ha : Measurable a) (hr : Measurable r) :
    Measurable (fun t => appendRecord y k (a t) (r t)) := by
  apply Measurable.of_eval
  intro j
  rcases lt_trichotomy j k with hj | rfl | hj
  · simp only [appendRecord,ite_eq_left hj]
    exact ha.eval
  · simp only [appendRecord,ite_eq_right (lt_irrefl _),ite_true]
    exact ha.eval.fst.prodMk hr.snd
  simp only [appendRecord,ite_eq_right (not_lt.mpr hj.le),ite_eq_right (ne_of_gt hj)]
  exact hr.fst.prodMk measurable_const

private def advance (f : ℕ → X → U → X × Y) (y : Y) (k : ℕ)
    (t : (ℕ → X × Y) × U) :=
  appendRecord y k t.1 (f k (t.1 k).1 t.2)

private theorem measurable_advance (hf : ∀ k, Measurable (Function.uncurry (f k)))
    (y : Y) (k : ℕ) : Measurable (advance f y k) :=
  measurable_appendRecord y k measurable_fst
    ((hf k).comp (measurable_fst.eval.fst.prodMk measurable_snd))

variable (π : Measure X) (μ : Measure U) (ν : Measure V)
  [IsProbabilityMeasure π] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure π] in
private theorem recordTo_zero (f : ℕ → X → U → X × Y) (y : Y) :
    (π.prod (Measure.infinitePi fun _ : ℕ => μ)).map (recordTo f y 0) =
      π.map (fun x _ => (x,y) : X → ℕ → X × Y) := by
  let F := (fun x _ => (x,y) : X → ℕ → X × Y)
  have hF : Measurable F := Measurable.of_eval fun _ => measurable_id.prodMk measurable_const
  have hp : MeasurePreserving Prod.fst (π.prod (Measure.infinitePi fun _ : ℕ => μ)) π :=
    measurePreserving_fst
  have he : recordTo f y 0 = F ∘ Prod.fst := by
    funext ζ j
    simp [recordTo,pathState,F]
  rw [he,← Measure.map_map hF hp.measurable,hp.map_eq]

private theorem recordTo_succ (hf : ∀ k, Measurable (Function.uncurry (f k))) (y : Y) (k : ℕ) :
    (π.prod (Measure.infinitePi fun _ : ℕ => μ)).map (recordTo f y (k+1)) =
      (((π.prod (Measure.infinitePi fun _ : ℕ => μ)).map (recordTo f y k)).prod μ).map
        (advance f y k) := by
  let : Inhabited U := ⟨(ae_of_all μ fun _ => trivial).exists.choose⟩
  have hp := past_map π μ k (measurable_recordTo hf y k) (recordTo_past y k)
  rw [← hp,Measure.map_map (measurable_advance hf y k)
    ((measurable_recordTo hf y k).prodMk measurable_snd.eval)]
  congr 1
  funext ζ j
  rcases lt_trichotomy j k with hj | rfl | hj
  · simp only [Function.comp_apply,recordTo,advance,appendRecord,ite_eq_left hj,
      ite_eq_left (Nat.lt_succ_of_lt hj)]
  · simp [recordTo,advance,appendRecord,path]
  simp only [Function.comp_apply,recordTo,advance,appendRecord,
    ite_eq_right (not_lt.mpr (Nat.succ_le_of_lt hj)),ite_eq_right (not_lt.mpr hj.le),
    ite_eq_right (ne_of_gt hj),ite_eq_right (lt_irrefl k),pathState]

omit [IsProbabilityMeasure π] [IsProbabilityMeasure μ] in
private theorem path_restrict (hf : ∀ k, Measurable (Function.uncurry (f k))) (y : Y)
    (s : Finset ℕ) (k : ℕ) (hk : s ⊆ Finset.range k) :
    ((π.prod (Measure.infinitePi fun _ : ℕ => μ)).map (path f)).map
        (s.restrict (π := fun _ => X × Y)) =
      ((π.prod (Measure.infinitePi fun _ : ℕ => μ)).map (recordTo f y k)).map s.restrict := by
  rw [Measure.map_map s.measurable_restrict (measurable_path hf),
    Measure.map_map s.measurable_restrict (measurable_recordTo hf y k)]
  congr 1
  funext ζ j
  exact (ite_eq_left (Finset.mem_range.mp (hk j.property))).symm

/-- The initial state, all later states and all recorded choices have
the same joint law under either simulator. -/
theorem path_law [Nonempty Y] (hf : ∀ k, Measurable (Function.uncurry (f k)))
    (hg : ∀ k, Measurable (Function.uncurry (g k)))
    (he : ∀ k x, μ.map (f k x) = ν.map (g k x)) :
    (π.prod (Measure.infinitePi fun _ : ℕ => μ)).map (path f) =
      (π.prod (Measure.infinitePi fun _ : ℕ => ν)).map (path g) := by
  let y := Classical.choice (inferInstance : Nonempty Y)
  have h (k : ℕ) :
      (π.prod (Measure.infinitePi fun _ : ℕ => μ)).map (recordTo f y k) =
      (π.prod (Measure.infinitePi fun _ : ℕ => ν)).map (recordTo g y k) := by
    induction k with
    | zero => rw [recordTo_zero π μ f,recordTo_zero π ν g]
    | succ k ih =>
      rw [recordTo_succ π μ hf,recordTo_succ π ν hg,ih]
      refine map_prod_eq _ μ ν (measurable_advance hf y k) (measurable_advance hg y k) ?_
      intro a
      have hm : Measurable (appendRecord y k a) :=
        measurable_appendRecord y k measurable_const measurable_id
      change μ.map (appendRecord y k a ∘ f k (a k).1) =
        ν.map (appendRecord y k a ∘ g k (a k).1)
      rw [← Measure.map_map hm (hf k).of_uncurry_left,
        ← Measure.map_map hm (hg k).of_uncurry_left,he]
  let F := fun s : Finset ℕ =>
    ((π.prod (Measure.infinitePi fun _ : ℕ => μ)).map (path f)).map
      (s.restrict (π := fun _ => X × Y))
  refine IsProjectiveLimit.unique (P := F) (fun _ => rfl) ?_
  intro s
  obtain ⟨k,hk⟩ := s.exists_nat_subset_range
  unfold F
  rw [path_restrict π ν hg y s k hk,path_restrict π μ hf y s k hk,h]

end ParticleReview.Location
