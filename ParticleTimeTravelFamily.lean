module

public import ParticleTimeTravelMotionPath
public import ParticleTimeTravelFirst

/-! # Detecting extinction immediately after deletion -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling NestedSampling.ProofPlan
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {n : ℕ}

def timeTravelAlive (n J t : ℕ) (i : Label n) : Set (Noise M.toSamplerData n) :=
  {ω | ∃ a, resetFamily (.gaussian M) n ω J (J+t) a = i}

def timeTravelSurvives (n J t : ℕ) (i : Label n) : Set (Noise M.toSamplerData n) :=
  {ω | ∃ a, a ≠ victimLabel (.gaussian M) n (J+t) ω ∧
    resetFamily (.gaussian M) n ω J (J+t) a = i}

theorem measurable_timeTravelAlive (n J t : ℕ) (i : Label n) :
    MeasurableSet[completedFiltration M.toSamplerData n (J+t)] (timeTravelAlive M n J t i) := by
  unfold timeTravelAlive
  rw [ofPred_exists]
  exact MeasurableSet.iUnion fun a => measurableSet_eq_fun
    ((measurable_pi_apply a).comp (measurable_resetFamily (.gaussian M) n J (J+t))) measurable_const

theorem measurable_timeTravelSurvives (n J t : ℕ) (i : Label n) :
    MeasurableSet[deletionSigma M.toSamplerData n (J+t)] (timeTravelSurvives M n J t i) := by
  unfold timeTravelSurvives
  rw [ofPred_exists]
  have hr := (measurable_resetFamily (.gaussian M) n J (J+t)).mono
    (completed_le_deletionSigma M.toSamplerData n (J+t)) le_rfl
  exact MeasurableSet.iUnion fun a => (measurableSet_eq_fun measurable_const
    (measurable_victimLabel (.gaussian M) n (J+t))).compl.inter
      (measurableSet_eq_fun ((measurable_pi_apply a).comp hr) measurable_const)

theorem time_travel_survives (n J t : ℕ) (i : Label n) :
    timeTravelAlive M n J (t+1) i ⊆ timeTravelSurvives M n J t i := by
  rintro ω ⟨a,ha⟩
  let S := RefreshSchedule.gaussian M
  rw [Nat.add_succ,resetFamily_succ S n ω (Nat.le_add_right J t),Function.update_apply] at ha
  split at ha
  · exact ⟨parentLabel S n (J+t) ω,Fin.succAbove_ne _ _,ha⟩
  · exact ⟨a,by assumption,ha⟩

theorem time_travel_displacement (ω : Noise M.toSamplerData n) {R : ℝ} {j B t : ℕ}
    (h : timeMotion M n j (B+t) ω ≤ R)
    {a i : Label n} (ha : resetFamily (.gaussian M) n ω (j+B) (j+B+t) a = i) :
    ‖live M.toSamplerData n ω (j+B+t) a - live M.toSamplerData n ω (j+B) i‖ ≤ R := by
  rw [← ha,add_assoc j]
  have ht := time_motion_ancestor M ω j (Nat.le_add_right B t) a
  exact (le_add_of_nonneg_left (timeMotionLength_nonneg M n j B ω _)).trans
    (ht.trans ((timeMotionLength_le M n j (B+t) ω a).trans h))

end ParticleReview.Shrinking
