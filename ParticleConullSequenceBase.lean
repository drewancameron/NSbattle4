module

public import ParticleConullBase
public import ParticlePlateauSequence

/-! # Labelled runs with an arbitrary implementation of the proposals

Use the target initial law, priority rule and strict test of a presentation.
The implementation supplies its own draw functions and need not share the
coupling of the presentation with the smooth schedule. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
namespace ParticleReview.Conull.Presentation
variable {d n : ℕ} {M : Model d} {S : RefreshSchedule M} {E : Type*}
  [MeasurableSpace E] (P : Presentation S E)
  (D : Fin M.T → E → Point d × ℝ → E)

def simStep (i : Fin M.T) (level : ℝ) (x : E) (e : Point d × ℝ) : E :=
  let y := D i x e
  if level < P.likelihood y then y else x

def simWalk (level : ℝ) (x : E) (steps : Fin M.T → Point d × ℝ) : E :=
  (List.finRange M.T).foldl (fun z i => P.simStep D i level z (steps i)) x

def simEventBirth (X : Label n → E) (e : EventNoise M.toSamplerData n) (i : Label n) : E :=
  P.simWalk D (P.likelihood (X i)) (X (i.succAbove e.2.1)) e.2.2

/-- The cloud after k events. Only the deleted slot is updated. -/
def simLive (n : ℕ) (ζ : TargetNoise M E n) : ℕ → Label n → E
  | 0 => ζ.1
  | k+1 =>
    let X := simLive n ζ k
    let e := ζ.2 k
    let i := P.victim X e.1
    Function.update X i (P.simEventBirth D X e i)

/-- Each cloud is paired with the priority order and survivor code used
in the following event. -/
def simSequence (n : ℕ) (ζ : TargetNoise M E n) : RankPresentation.Sequence E n :=
  fun k => (P.simLive D n ζ k, (ζ.2 k).1, (ζ.2 k).2.1)

theorem simLive_draw : P.simLive P.draw = P.targetLive := by
  funext n ζ k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [simLive, targetLive, ih]
    rfl

variable {D} (hD : ∀ i, Measurable (Function.uncurry (D i)))
include hD

theorem measurable_simStep {A : Type*} [MeasurableSpace A] (i : Fin M.T)
    {level : A → ℝ} {x : A → E} {e : A → Point d × ℝ}
    (hl : Measurable level) (hx : Measurable x) (he : Measurable e) :
    Measurable fun a => P.simStep D i (level a) (x a) (e a) := by
  have hy : Measurable (fun a => D i (x a) (e a)) := (hD i).comp (hx.prodMk he)
  exact Measurable.ite (measurableSet_lt hl (P.measurable_likelihood.comp hy)) hy hx

theorem measurable_simWalk {A : Type*} [MeasurableSpace A]
    {level : A → ℝ} {x : A → E} {steps : A → Fin M.T → Point d × ℝ}
    (hl : Measurable level) (hx : Measurable x) (hs : Measurable steps) :
    Measurable fun a => P.simWalk D (level a) (x a) (steps a) := by
  unfold simWalk
  induction List.finRange M.T generalizing x with
  | nil => exact hx
  | cons i js ih => exact ih (P.measurable_simStep hD i hl hx hs.eval)

theorem measurable_simEventBirth {A : Type*} [MeasurableSpace A]
    {X : A → Label n → E} {e : A → EventNoise M.toSamplerData n} {i : A → Label n}
    (hX : Measurable X) (he : Measurable e) (hi : Measurable i) :
    Measurable fun a => P.simEventBirth D (X a) (e a) (i a) := by
  have hsel {j : A → Label n} (hj : Measurable j) : Measurable (fun a => X a (j a)) :=
    (measurable_from_prod_countable_left (f := fun p : (Label n → E) × Label n => p.1 p.2)
      measurable_pi_apply).comp (hX.prodMk hj)
  have hseed : Measurable (fun a => (i a).succAbove (e a).2.1) :=
    (Measurable.of_discrete (f := fun p : Label n × Fin (n+1) => p.1.succAbove p.2)).comp
      (hi.prodMk he.snd.fst)
  exact P.measurable_simWalk hD (P.measurable_likelihood.comp (hsel hi)) (hsel hseed) he.snd.snd

theorem measurable_simLive (n k : ℕ) : Measurable (fun ζ => P.simLive D n ζ k) := by
  induction k with
  | zero => exact measurable_fst
  | succ k ih =>
    let e := fun ζ : TargetNoise M E n => ζ.2 k
    let i := fun ζ => P.victim (P.simLive D n ζ k) (e ζ).1
    have he : Measurable e := measurable_snd.eval
    have hi : Measurable i := (P.measurable_victim n).comp (ih.prodMk he.fst)
    apply Measurable.of_eval
    intro j
    simp only [simLive, Function.update_apply]
    exact Measurable.ite (measurableSet_eq_fun measurable_const hi)
      (P.measurable_simEventBirth hD ih he hi) ih.eval

theorem measurable_simSequence (n : ℕ) : Measurable (P.simSequence D n) :=
  Measurable.of_eval fun k => (P.measurable_simLive hD n k).prodMk
    (measurable_snd.eval.fst.prodMk measurable_snd.eval.snd.fst)

end ParticleReview.Conull.Presentation
