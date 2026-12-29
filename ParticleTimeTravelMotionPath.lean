module

public import ParticleTimeTravelMotionBound
public import ParticleTimeTravelStep

/-! # Distances to the actual ancestors inside an epoch

On the original row, every segment of the ancestry has displacement
bounded by its increment of raw length. In particular, the starting and
midpoint ancestors of each terminal label meet both distance requirements
of the geometric step.
-/

@[expose] public section
noncomputable section
open NestedSampling Set
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {n : ℕ} (ω : Noise M.toSamplerData n)

private theorem motion_live_succ (j : ℕ) :
    live M.toSamplerData n ω (j+1) =
    Function.update (live M.toSamplerData n ω j) (victimLabel (.gaussian M) n j ω)
      (eventBirth M.toSamplerData (live M.toSamplerData n ω j) (ω.2 j)
        (victimLabel (.gaussian M) n j ω)) := by
  rw [live,victimLabel,RefreshSchedule.gaussian_live]

/-- The cumulative length at a midpoint ancestor plus the distance
from it to a descendant is at most the descendant's raw length. -/
theorem time_motion_ancestor (j : ℕ) {m k : ℕ} (hm : m ≤ k) (b : Label n) :
    let c := resetFamily (.gaussian M) n ω (j+m) (j+k) b
    timeMotionLength M n j m ω c +
      ‖live M.toSamplerData n ω (j+k) b - live M.toSamplerData n ω (j+m) c‖ ≤
      timeMotionLength M n j k ω b := by
  induction k generalizing b with
  | zero =>
    have h : m = 0 := Nat.eq_zero_of_le_zero hm
    subst m
    simp [resetFamily_of_le _ _ _ (le_refl _)]
  | succ k ih =>
    rcases eq_or_lt_of_le hm with h|h
    · subst m
      simp [resetFamily_of_le _ _ _ (le_refl _)]
    have hm' : m ≤ k := Nat.le_of_lt_succ h
    have ht : j+m ≤ j+k := Nat.add_le_add_left hm' j
    let v := victimLabel (.gaussian M) n (j+k) ω
    let p := parentLabel (.gaussian M) n (j+k) ω
    let X := live M.toSamplerData n ω (j+k)
    let c := resetFamily (.gaussian M) n ω (j+m) (j+k) p
    let y := eventBirth M.toSamplerData X (ω.2 (j+k)) v
    dsimp only
    rw [← Nat.add_assoc,resetFamily_succ _ _ _ ht,motion_live_succ,timeMotionLength_succ]
    by_cases hb : b = v
    · subst b
      simp only [v,Function.update_self]
      have hstep : ‖y - X p‖ ≤ timeMotionRaw M (ω.2 (j+k)).2.2 :=
        time_motion_birth M X (ω.2 (j+k)) v
      have hl : timeMotionLength M n j m ω c +
          ‖X p - live M.toSamplerData n ω (j+m) c‖ ≤ timeMotionLength M n j k ω p := ih hm' p
      change timeMotionLength M n j m ω c + ‖y - live M.toSamplerData n ω (j+m) c‖ ≤
        timeMotionLength M n j k ω p + timeMotionRaw M (ω.2 (j+k)).2.2
      linarith only [hl,hstep,norm_sub_le_norm_sub_add_norm_sub y (X p)
        (live M.toSamplerData n ω (j+m) c)]
    · unfold v at hb
      simp only [Function.update_of_ne hb]
      exact ih hm' b

/-- One maximum bounds the sum of both displacements, for all choices
of the terminal label and the intermediate time. -/
theorem time_motion_midpoint (j : ℕ) {m k : ℕ} (hm : m ≤ k) (b : Label n) :
    let c := resetFamily (.gaussian M) n ω (j+m) (j+k) b
    let a := resetFamily (.gaussian M) n ω j (j+m) c
    let p := live M.toSamplerData n ω (j+m) c
    ‖p - live M.toSamplerData n ω j a‖ +
      ‖live M.toSamplerData n ω (j+k) b - p‖ ≤ timeMotion M n j k ω := by
  let c := resetFamily (.gaussian M) n ω (j+m) (j+k) b
  have h := time_motion_ancestor M ω j (Nat.zero_le m) c
  simp only [Nat.add_zero,timeMotionLength,zero_add] at h
  exact (add_le_add h le_rfl).trans
    ((time_motion_ancestor M ω j hm b).trans (timeMotionLength_le M n j k ω b))

/-- A geometric witness for each midpoint label with a terminal
descendant suffices for the epoch step using the raw travel maximum. -/
theorem time_travel_step_of_motion {l i m : ℕ} {R u G : ℝ}
    (hm : m ≤ l) (hR : 0 ≤ R)
    (hw : 0 < G → ∀ b : Label n,
      let c := resetFamily (.gaussian M) n ω (l*i+m) (l*(i+1)) b
      let p := live M.toSamplerData n ω (l*i+m) c
      ∃ y ∈ timeTravelCut M n ω (l*i+m), ‖y-p‖ ≤ 2*R ∧
        ∀ x ∈ timeTravelCut M n ω (l*(i+1)), u*G ≤ ‖y-x‖) :
    TimeTravelStep M ω l i R u G (timeMotion M n (l*i) l ω) := by
  apply time_travel_step_of_midpoint M ω (Nat.le_add_right (l*i) m) hR
  intro b
  let c := resetFamily (.gaussian M) n ω (l*i+m) (l*(i+1)) b
  refine ⟨resetFamily (.gaussian M) n ω (l*i) (l*i+m) c,c,?_,?_,fun hg => hw hg b⟩
  · have h := time_motion_midpoint M ω (l*i) hm b
    unfold c
    rw [Nat.mul_succ]
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans h
  · have h := time_motion_midpoint M ω (l*i) hm b
    unfold c
    rw [Nat.mul_succ]
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans h

end ParticleReview.Shrinking
