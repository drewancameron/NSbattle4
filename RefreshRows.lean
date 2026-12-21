module

public import RefreshWalk

/-! # Labelled nested sampling rows with a fixed refreshment schedule

The primitive law is the original iid initial cloud times an infinite sequence
of independent event blocks. The schedule determines the live process on it. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace NestedSampling.RefreshSchedule
variable {d n : ℕ} {M : Model d} (S : RefreshSchedule M)

def eventBirth (X : Label n → Point d) (e : EventNoise M.toSamplerData n) (i : Label n) : Point d :=
  S.walk (M.mass (X i)) (X (i.succAbove e.2.1)) e.2.2

def live (n : ℕ) (ω : Noise M.toSamplerData n) : ℕ → Label n → Point d
  | 0 => ω.1
  | k+1 =>
    let X := live n ω k
    let e := ω.2 k
    let i := victim M.toSamplerData X e.1
    Function.update X i (S.eventBirth X e i)

/-- As in the original row, the first event is numbered one. -/
def deleted (n : ℕ) (ω : Noise M.toSamplerData n) (j : ℕ) : Point d :=
  let X := S.live n ω (j-1)
  X (victim M.toSamplerData X (ω.2 (j-1)).1)

def birth (n : ℕ) (ω : Noise M.toSamplerData n) (j : ℕ) : Point d :=
  let X := S.live n ω (j-1)
  let e := ω.2 (j-1)
  S.eventBirth X e (victim M.toSamplerData X e.1)

private theorem measurable_select {A : Type*} [MeasurableSpace A]
    {X : A → Label n → Point d} (hX : Measurable X) {i : A → Label n} (hi : Measurable i) :
    Measurable (fun a => X a (i a)) :=
  (measurable_from_prod_countable_left (f := fun p : (Label n → Point d) × Label n =>
    p.1 p.2) measurable_pi_apply).comp (hX.prodMk hi)

theorem measurable_eventBirth {A : Type*} [MeasurableSpace A]
    {X : A → Label n → Point d} {e : A → EventNoise M.toSamplerData n} {i : A → Label n}
    (hX : Measurable X) (he : Measurable e) (hi : Measurable i) :
    Measurable fun a => S.eventBirth (X a) (e a) (i a) := by
  have hseed : Measurable (fun a => (i a).succAbove (e a).2.1) :=
    (Measurable.of_discrete (f := fun p : Label n × Fin (n+1) => p.1.succAbove p.2)).comp
      (hi.prodMk he.snd.fst)
  exact S.measurable_walk (M.measurable_mass.comp (measurable_select hX hi))
    (measurable_select hX hseed) he.snd.snd

theorem measurable_live (n k : ℕ) : Measurable (fun ω => S.live n ω k) := by
  induction k with
  | zero => exact measurable_fst
  | succ k ih =>
    let e := fun ω : Noise M.toSamplerData n => ω.2 k
    let i := fun ω => victim M.toSamplerData (S.live n ω k) (e ω).1
    have he : Measurable e := measurable_snd.eval
    have hi : Measurable i := (measurable_victim M.toSamplerData n).comp (ih.prodMk he.fst)
    apply Measurable.of_eval
    intro j
    simp only [live, Function.update_apply]
    exact Measurable.ite (measurableSet_eq_fun measurable_const hi)
      (S.measurable_eventBirth ih he hi) ih.eval

theorem measurable_deleted (n j : ℕ) : Measurable (fun ω => S.deleted n ω j) :=
  measurable_select (S.measurable_live n (j-1))
    ((measurable_victim M.toSamplerData n).comp ((S.measurable_live n (j-1)).prodMk
      ((measurable_pi_apply (j-1)).comp measurable_snd).fst))

theorem measurable_birth (n j : ℕ) : Measurable (fun ω => S.birth n ω j) := by
  have hX := S.measurable_live n (j-1)
  have he : Measurable (fun ω : Noise M.toSamplerData n => ω.2 (j-1)) := measurable_snd.eval
  exact S.measurable_eventBirth hX he ((measurable_victim M.toSamplerData n).comp (hX.prodMk he.fst))

end NestedSampling.RefreshSchedule
