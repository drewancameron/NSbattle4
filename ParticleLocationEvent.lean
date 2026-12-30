module

public import ParticleLocationWalk
public import ParticleLocationPath

/-! # One complete event with direct location draws

The selector uses the previous cloud and the new deletion order. The
walk then starts at the chosen surviving label. Both updates retain the
order and the parent index alongside the next cloud, so equality of
their laws includes the choices used to report or reconstruct births. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Location
open Menu

variable {d n : ℕ} {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]

abbrev DirectEvent (M : Model d) (Ω : Type*) (n : ℕ) :=
  OrderCode n × Fin (n+1) × (Fin M.T → Ω)

def directEventLaw (M : Model d) (μ : Measure Ω) (n : ℕ) : Measure (DirectEvent M Ω n) :=
  (uniformFinite (OrderCode n)).prod
    ((uniformFinite (Fin (n+1))).prod (Measure.pi fun _ : Fin M.T => μ))

instance (M : Model d) (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (directEventLaw M μ n) := by
  unfold directEventLaw
  infer_instance

def directUpdate (M : Model d) (z : E → ℝ) (f : Gate.Shape → E → Ω → E)
    (C : Selector E Gate.Shape) (k : ℕ) (X : Label n → E) (b : DirectEvent M Ω n) :
    (Label n → E) × OrderCode n × Fin (n+1) :=
  let v := victimRank z X b.1
  let p := C.c n k X b.1
  let x := X (v.succAbove b.2.1)
  (Function.update X v (directWalk M.T z (f p) (z (X v)) x b.2.2),b.1,b.2.1)

variable {M : Model d} {π : Measure E} [IsProbabilityMeasure π]
    {F : Family E π} {z : E → ℝ} {f : Gate.Shape → E → Ω → E}
    (D : Lift M π z (fun p _ => F.kernel p)) (C : Selector E Gate.Shape)

def nativeUpdate (k : ℕ) (X : Label n → E) (b : EventNoise M.toSamplerData n) :
    (Label n → E) × OrderCode n × Fin (n+1) :=
  (Function.update X (victimRank z X b.1) (D.targetEventBirth C k X b),b.1,b.2.1)

private theorem measurable_replace {Λ : Type*} [MeasurableSpace Λ]
    {X : Λ → Label n → E} {v : Λ → Label n} {x : Λ → E} (hX : Measurable X)
    (hv : Measurable v) (hx : Measurable x) :
    Measurable (fun t => Function.update (X t) (v t) (x t)) := by
  apply Measurable.of_eval
  intro j
  simp only [Function.update_apply]
  exact Measurable.ite (measurableSet_eq_fun measurable_const hv) hx hX.eval

private theorem measurable_selected_walk {Λ : Type*} [MeasurableSpace Λ] {T : ℕ}
    (hz : Measurable z) (hf : Measurable (fun t : Gate.Shape × E × Ω => f t.1 t.2.1 t.2.2))
    {p : Λ → Gate.Shape} {w : Λ → ℝ} {x : Λ → E} {u : Λ → Fin T → Ω}
    (hp : Measurable p) (hw : Measurable w) (hx : Measurable x) (hu : Measurable u) :
    Measurable (fun t => directWalk T z (f (p t)) (w t) (x t) (u t)) := by
  unfold directWalk
  induction List.finRange T generalizing x with
  | nil => exact hx
  | cons i l ih =>
    have hy : Measurable (fun t => f (p t) (x t) (u t i)) :=
      hf.comp (hp.prodMk (hx.prodMk hu.eval))
    exact ih (Measurable.ite (measurableSet_lt (hz.comp hy) hw) hy hx)

theorem measurable_nativeUpdate [D.Joint] (n k : ℕ) :
    Measurable (Function.uncurry (nativeUpdate (n := n) D C k)) :=
  (measurable_replace measurable_fst (D.measurable_targetVictim C k measurable_fst
    measurable_snd.fst) (D.measurable_targetEventBirth C k measurable_fst measurable_snd)).prodMk
      (measurable_snd.fst.prodMk measurable_snd.snd.fst)

include D in
theorem measurable_directUpdate (n k : ℕ)
    (hf : Measurable (fun t : Gate.Shape × E × Ω => f t.1 t.2.1 t.2.2)) :
    Measurable (Function.uncurry (directUpdate (n := n) M z f C k)) := by
  let Λ := (Label n → E) × DirectEvent M Ω n
  have hv : Measurable (fun t : Λ => victimRank z t.1 t.2.1) :=
    D.measurable_targetVictim C k measurable_fst measurable_snd.fst
  have hi := (Measurable.of_discrete (f := fun q : Label n × Fin (n+1) =>
    q.1.succAbove q.2)).comp (hv.prodMk measurable_snd.snd.fst)
  have hw := D.vector_measurable_rank.comp (Mix.measurable_select measurable_fst hv)
  have hp : Measurable (fun t : Λ => C.c n k t.1 t.2.1) :=
    (C.measurable n k).comp (measurable_fst.prodMk measurable_snd.fst)
  exact (measurable_replace measurable_fst hv (measurable_selected_walk D.vector_measurable_rank
    hf hp hw (Mix.measurable_select measurable_fst hi) measurable_snd.snd.snd)).prodMk
      (measurable_snd.fst.prodMk measurable_snd.snd.fst)

/-- Fix the entire previous cloud. The law includes the next cloud
and both of the discrete choices, with no exceptional initial states. -/
theorem update_law [D.Joint] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (k : ℕ) (X : Label n → E)
    (hf : Measurable (fun t : Gate.Shape × E × Ω => f t.1 t.2.1 t.2.2))
    (hl : ∀ p x, μ.map (f p x) = F.kernel p x) :
    (eventLaw M.toSamplerData n).map (nativeUpdate D C k X) =
      (directEventLaw M μ n).map (directUpdate M z f C k X) := by
  have hn : Measurable (nativeUpdate D C k X) := (measurable_nativeUpdate D C n k).of_uncurry_left
  have hd : Measurable (directUpdate M z f C k X) :=
    (measurable_directUpdate D C n k hf).of_uncurry_left
  rw [eventLaw,directEventLaw]
  refine map_prod_eq _ _ _ hn hd fun o => ?_
  refine map_prod_eq _ _ _ (hn.comp measurable_prodMk_left) (hd.comp measurable_prodMk_left)
    fun i => ?_
  let v := victimRank z X o
  let p := C.c n k X o
  let x := X (v.succAbove i)
  let w := z (X v)
  let H := fun y => (Function.update X v y,o,i)
  have hH : Measurable H := (measurable_replace measurable_const measurable_const
    measurable_id).prodMk measurable_const
  have hp : Measurable (Function.uncurry (f p)) :=
    hf.comp (measurable_const.prodMk measurable_id)
  have ha : Measurable ((D.presentation p).walk (1-w) x) :=
    (D.presentation p).measurable_walk measurable_const measurable_const measurable_id
  have hb : Measurable (directWalk M.T z (f p) w x) :=
    (measurable_directWalk _ D.vector_measurable_rank hp w).of_uncurry_left
  change (Measure.pi fun _ : Fin M.T => M.toSamplerData.proposal.prod unitDraw).map
    (H ∘ (D.presentation p).walk (1-(D.presentation p).rank (X v)) x) =
      (Measure.pi fun _ : Fin M.T => μ).map (H ∘ directWalk M.T z (f p) w x)
  rw [D.rank_eq,← Measure.map_map hH ha,← Measure.map_map hH hb,
    directWalk_law D p hp (hl p) w x]

end ParticleReview.Location
