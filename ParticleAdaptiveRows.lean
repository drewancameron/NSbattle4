module

public import RefreshRows
import all ConditionalBirth

/-! # Target A. Rows with a schedule chosen before the seed draw

At event k+1 the rule sees the cloud after k replacements and the new
deletion order. Its schedule is frozen for this birth. Only the realized
birth map needs joint measurability, so there is no measurable-space
assumption on the type of schedules. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling NestedSampling.ProofPlan
namespace ParticleReview
variable {d n : ℕ}

structure AdaptiveRule (M : Model d) where
  select : (n k : ℕ) → (Label n → Point d) → OrderCode n → RefreshSchedule M
  measurable_eventBirth : ∀ n k : ℕ,
    Measurable (fun p : (Label n → Point d) × EventNoise M.toSamplerData n =>
      (select n k p.1 p.2.1).eventBirth p.1 p.2 (victim M.toSamplerData p.1 p.2.1))

namespace AdaptiveRule
variable {M : Model d} (A : AdaptiveRule M)

def eventBirth (k : ℕ) (X : Label n → Point d) (e : EventNoise M.toSamplerData n) :=
  (A.select n k X e.1).eventBirth X e (victim M.toSamplerData X e.1)

theorem measurable_eventBirth_comp {Ω : Type*} [MeasurableSpace Ω] (k : ℕ)
    {X : Ω → Label n → Point d} {e : Ω → EventNoise M.toSamplerData n}
    (hX : Measurable X) (he : Measurable e) :
    Measurable (fun ω => A.eventBirth k (X ω) (e ω)) :=
  by
    have h := (A.measurable_eventBirth n k).comp (hX.prodMk he)
    simpa only [Function.comp_def,eventBirth] using h

def live (n : ℕ) (ω : Noise M.toSamplerData n) : ℕ → Label n → Point d
  | 0 => ω.1
  | k+1 =>
    let X := live n ω k
    let e := ω.2 k
    Function.update X (victim M.toSamplerData X e.1) (A.eventBirth k X e)

/-- Deletions and births are numbered starting at one. -/
def deleted (n : ℕ) (ω : Noise M.toSamplerData n) (j : ℕ) : Point d :=
  let X := A.live n ω (j-1)
  X (victim M.toSamplerData X (ω.2 (j-1)).1)

def birth (n : ℕ) (ω : Noise M.toSamplerData n) (j : ℕ) : Point d :=
  A.eventBirth (j-1) (A.live n ω (j-1)) (ω.2 (j-1))

theorem measurable_live (n k : ℕ) : Measurable (fun ω => A.live n ω k) := by
  induction k with
  | zero => exact measurable_fst
  | succ k ih =>
    let e := fun ω : Noise M.toSamplerData n => ω.2 k
    let i := fun ω => victim M.toSamplerData (A.live n ω k) (e ω).1
    have he : Measurable e := measurable_snd.eval
    have hi : Measurable i := (measurable_victim M.toSamplerData n).comp (ih.prodMk he.fst)
    apply Measurable.of_eval
    intro j
    simp only [live,Function.update_apply]
    exact Measurable.ite (measurableSet_eq_fun measurable_const hi)
      (A.measurable_eventBirth_comp k ih he) ih.eval

theorem measurable_birth (n j : ℕ) : Measurable (fun ω => A.birth n ω j) :=
  A.measurable_eventBirth_comp _ (A.measurable_live n (j-1))
    ((measurable_pi_apply (j-1)).comp measurable_snd)

theorem measurable_deleted (n j : ℕ) : Measurable (fun ω => A.deleted n ω j) :=
  measurable_select (A.measurable_live n (j-1))
    ((measurable_victim M.toSamplerData n).comp ((A.measurable_live n (j-1)).prodMk
      ((measurable_pi_apply (j-1)).comp measurable_snd).fst))

theorem live_congr_history (n k : ℕ) {ω ω' : Noise M.toSamplerData n}
    (h0 : ω.1 = ω'.1) (h : ∀ j < k, ω.2 j = ω'.2 j) : A.live n ω k = A.live n ω' k := by
  induction k with
  | zero => exact h0
  | succ k ih => simp only [live,ih (fun j hj => h j (Nat.lt_succ_of_lt hj)),h k k.lt_succ_self]

/-- Evaluate the state on a history by filling unused event blocks arbitrarily. -/
def historyLive (n k : ℕ) (h : DeletionHistory M.toSamplerData n k) :=
  A.live n (h.1, fun j => if hj : j < k then h.2.1 ⟨j,hj⟩ else (h.2.2,0,fun _ => (0,0))) k

theorem measurable_historyLive (n k : ℕ) : Measurable (A.historyLive n k) := by
  apply (A.measurable_live n k).comp
  apply measurable_fst.prodMk
  apply Measurable.of_eval
  intro j
  by_cases hj : j < k <;> simp [hj] <;> fun_prop

theorem historyLive_eq (n k : ℕ) (ω : Noise M.toSamplerData n) :
    A.historyLive n k (deletionHistory M.toSamplerData n k ω) = A.live n ω k := by
  unfold historyLive
  apply A.live_congr_history n k
  · rfl
  intro j hj
  simp [deletionHistory,hj]

theorem measurable_live_deletionHistory (n k : ℕ) :
    Measurable[MeasurableSpace.comap (deletionHistory M.toSamplerData n k) inferInstance]
      (fun ω => A.live n ω k) := by
  simpa only [Function.comp_def,historyLive_eq] using
    (A.measurable_historyLive n k).comp (comap_measurable (deletionHistory M.toSamplerData n k))

theorem measurable_deleted_deletionHistory (n k : ℕ) :
    Measurable[MeasurableSpace.comap (deletionHistory M.toSamplerData n k) inferInstance]
      (fun ω => A.deleted n ω (k+1)) := by
  let D := M.toSamplerData
  have hX := A.measurable_historyLive n k
  have hd := measurable_select hX ((measurable_victim D n).comp (hX.prodMk measurable_snd.snd))
  convert hd.comp (comap_measurable (deletionHistory D n k)) using 1
  funext ω
  change _ = A.historyLive n k (deletionHistory D n k ω)
    (victim D (A.historyLive n k (deletionHistory D n k ω)) (ω.2 k).1)
  rw [A.historyLive_eq]
  rfl

/-- A schedule fixed in advance is a predictable rule on exactly the same noise. -/
def fixed (S : RefreshSchedule M) : AdaptiveRule M where
  select _ _ _ _ := S
  measurable_eventBirth n _ :=
    S.measurable_eventBirth measurable_fst measurable_snd
      ((measurable_victim M.toSamplerData n).comp (measurable_fst.prodMk measurable_snd.fst))

@[simp] theorem fixed_live (S : RefreshSchedule M) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    (fixed S).live n ω k = S.live n ω k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [live,ih]
    rfl

@[simp] theorem fixed_birth (S : RefreshSchedule M) (n : ℕ) (ω : Noise M.toSamplerData n) (j : ℕ) :
    (fixed S).birth n ω j = S.birth n ω j := by
  rw [birth,fixed_live]
  rfl

@[simp] theorem fixed_deleted (S : RefreshSchedule M) (n : ℕ) (ω : Noise M.toSamplerData n) (j : ℕ) :
    (fixed S).deleted n ω j = S.deleted n ω j := by
  simp only [deleted,fixed_live]
  rfl

end AdaptiveRule
end ParticleReview
