module

public import ParticleGrowingSelection
public import ParticleGrowingUpdate

/-! # Physical transitions with frozen parents

Use the pre-batch cloud and the same strict cut in all K walks (G2T.3).
A slot indexes a fresh block, independent of the seed selected by every
other slot. Repeated selections of a surviving label are allowed. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
namespace ParticleReview.Growing
variable {d n : ℕ} {M : Model d} (S : RefreshSchedule M) (k : Width n)

def draw (X : Label n → Point d) (o : OrderCode n) (u : Block M k) :=
  S.walk (cut M k X o) (X (survivor M k X o u.1)) u.2

def children (X : Label n → Point d) (e : Event M k) (i : Slot k) :=
  draw S k X e.1 (e.2 i)

def advance (X : Label n → Point d) (e : Event M k) :=
  substitute X (victims M k X e.1) (children S k X e)

def live (ω : Noise M k) : ℕ → Label n → Point d
  | 0 => ω.1
  | j+1 => advance S k (live ω j) (ω.2 j)

/-- Batch indices start at one. Index zero repeats the first batch. -/
def birth (ω : Noise M k) (j : ℕ) :=
  children S k (live S k ω (j-1)) (ω.2 (j-1))

def deleted (ω : Noise M k) (j : ℕ) (i : Slot k) :=
  let X := live S k ω (j-1)
  X (victims M k X (ω.2 (j-1)).1 i)

/-- The threshold used by batch j+1. -/
def threshold (ω : Noise M k) (j : ℕ) := cut M k (live S k ω j) (ω.2 j).1

private theorem measurable_apply {A I E : Type*} [MeasurableSpace A] [MeasurableSpace I]
    [Countable I] [MeasurableSingletonClass I] [MeasurableSpace E]
    {X : A → I → E} {i : A → I} (hx : Measurable X) (hi : Measurable i) :
    Measurable (fun a => X a (i a)) :=
  (measurable_from_prod_countable_left (f := fun p : (I → E) × I => p.1 p.2)
    measurable_pi_apply).comp (hx.prodMk hi)

theorem measurable_draw :
    Measurable (fun p : ((Label n → Point d) × OrderCode n) × Block M k =>
      draw S k p.1.1 p.1.2 p.2) :=
  S.measurable_walk ((measurable_cut M k).comp measurable_fst)
    (measurable_apply measurable_fst.fst
      (measurable_apply ((measurable_survivor M k).comp measurable_fst) measurable_snd.fst))
    measurable_snd.snd

theorem measurable_children {A : Type*} [MeasurableSpace A]
    {X : A → Label n → Point d} {e : A → Event M k} (hx : Measurable X) (he : Measurable e) :
    Measurable (fun a => children S k (X a) (e a)) := by
  apply Measurable.of_eval
  intro i
  have h := (measurable_draw S k).comp
    ((hx.prodMk he.fst).prodMk ((measurable_pi_apply i).comp he.snd))
  exact h

theorem measurable_advance {A : Type*} [MeasurableSpace A]
    {X : A → Label n → Point d} {e : A → Event M k} (hx : Measurable X) (he : Measurable e) :
    Measurable (fun a => advance S k (X a) (e a)) := by
  have hv := (measurable_victims M k).comp (hx.prodMk he.fst)
  have h := measurable_substitute hx hv (measurable_children S k hx he)
  exact h

theorem measurable_live (j : ℕ) : Measurable (fun ω => live S k ω j) := by
  induction j with
  | zero => exact measurable_fst
  | succ j ih => exact measurable_advance S k ih ((measurable_pi_apply j).comp measurable_snd)

theorem measurable_birth (j : ℕ) : Measurable (fun ω => birth S k ω j) :=
  measurable_children S k (measurable_live S k (j-1)) ((measurable_pi_apply (j-1)).comp measurable_snd)

theorem measurable_deleted (j : ℕ) : Measurable (fun ω => deleted S k ω j) := by
  have hx := measurable_live S k (j-1)
  have he : Measurable (fun ω : Noise M k => ω.2 (j-1)) := measurable_snd.eval
  apply Measurable.of_eval
  intro i
  have h := measurable_apply hx
    ((measurable_pi_apply i).comp ((measurable_victims M k).comp (hx.prodMk he.fst)))
  exact h

theorem measurable_threshold (j : ℕ) : Measurable (fun ω => threshold S k ω j) := by
  have he : Measurable (fun ω : Noise M k => ω.2 j) := measurable_snd.eval
  have h := (measurable_cut M k).comp ((measurable_live S k j).prodMk he.fst)
  exact h

end ParticleReview.Growing
