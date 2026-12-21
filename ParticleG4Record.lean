module

public import ParticleG4Count

/-! # G4. Marked records from a dependent live cloud

Starting at reset, each live slot and each later birth contributes once to its
historical family. Only the victim's slot changes. This keeps the surviving
labels at the boundary distinct even when several of them occupy one site.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- The founder's mark plus the marks of this family's births through event k. -/
def resetRecord (n b k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) (f : Point d → ℝ) :=
  f (S.live n ω b a) + ∑ j ∈ Finset.range k, (if b ≤ j then resetIncrement S n b j a ω else 0) * f (S.birth n ω (j+1))

/-- Survivors at event k+1, including ties other than the chosen victim. -/
def resetSurvivor (n b k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) (f : Point d → ℝ) :=
  ∑ j : Fin (n+1), (if resetSurvivorFamily S n b k ω j = a then (1:ℝ) else 0) *
    f (S.live n ω k ((victimLabel S n k ω).succAbove j))

theorem resetLive_one (n b k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) :
    resetLive S n b k a ω (fun _ => 1) = resetLiveCount S n b k a ω := by
  simp [resetLive,resetLiveCount]

theorem resetRecord_succ (n b k : ℕ) (hk : b ≤ k) (a : Label n) (ω : Noise M.toSamplerData n)
    (f : Point d → ℝ) :
    resetRecord S n b (k+1) a ω f = resetRecord S n b k a ω f +
      resetIncrement S n b k a ω * f (S.birth n ω (k+1)) := by
  simp only [resetRecord,Finset.sum_range_succ,ite_eq_left hk,add_assoc]

theorem resetLive_eq (n b k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) (f : Point d → ℝ) :
    resetLive S n b k a ω f =
      (if resetFamily S n ω b k (victimLabel S n k ω) = a then (1:ℝ) else 0) *
        f (S.deleted n ω (k+1)) + resetSurvivor S n b k a ω f :=
  Fin.sum_univ_succAbove (fun i => (if resetFamily S n ω b k i = a then (1:ℝ) else 0) *
    f (S.live n ω k i)) (victimLabel S n k ω)

theorem resetLive_succ (n b k : ℕ) (hk : b ≤ k) (a : Label n) (ω : Noise M.toSamplerData n) (f : Point d → ℝ) :
    resetLive S n b (k+1) a ω f =
      resetIncrement S n b k a ω * f (S.birth n ω (k+1)) + resetSurvivor S n b k a ω f := by
  let i := victimLabel S n k ω
  have he : resetFamily S n ω b (k+1) =
      Function.update (resetFamily S n ω b k) i (resetFamily S n ω b k (parentLabel S n k ω)) := resetFamily_succ S n ω hk
  have hl : S.live n ω (k+1) = Function.update (S.live n ω k) i (S.birth n ω (k+1)) := rfl
  rw [resetLive,Fin.sum_univ_succAbove _ i,he,hl,Function.update_self,Function.update_self]
  simp only [Function.update_of_ne (Fin.succAbove_ne _ _)]
  rfl

theorem resetRecord_eq_live_add_deleted (n b k : ℕ) (hk : b ≤ k) (a : Label n) (ω : Noise M.toSamplerData n)
    (f : Point d → ℝ) :
    resetRecord S n b k a ω f = resetLive S n b k a ω f +
      ∑ j ∈ Finset.Ico b k, (if resetFamily S n ω b j (victimLabel S n j ω) = a then (1:ℝ) else 0) *
        f (S.deleted n ω (j+1)) := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [resetLive_self]
    simp [resetRecord]
    exact Finset.sum_eq_zero fun j hj => by simp [(Finset.mem_range.mp hj).not_ge]
  | succ k hk ih =>
    rw [resetRecord_succ S n b k hk, ih, resetLive_succ S n b k hk,
      resetLive_eq S n b k, Finset.sum_Ico_succ_top hk]
    ring

theorem sum_resetLive (n b k : ℕ) (ω : Noise M.toSamplerData n) (f : Point d → ℝ) :
    (∑ a, resetLive S n b k a ω f) / population n = S.liveMean n ω k f := by
  unfold resetLive
  rw [Finset.sum_comm]
  simp [ite_mul,RefreshSchedule.liveMean,population]

theorem resetRecord_bound (n b k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n)
    {f : Point d → ℝ} {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    |resetRecord S n b k a ω f| ≤ C * resetRecordCount S n b k a ω := by
  unfold resetRecord resetRecordCount
  rw [mul_add,mul_one,Finset.mul_sum]
  refine (abs_add_le ..).trans (add_le_add (hb _) ((Finset.abs_sum_le_sum_abs ..).trans ?_))
  refine Finset.sum_le_sum fun j _ => ?_
  have h := (resetIncrement_bounds S n b j a ω).1
  by_cases hj : b ≤ j
  · rw [ite_eq_left hj,abs_mul,abs_of_nonneg h,mul_comm]
    exact mul_le_mul_of_nonneg_right (hb _) h
  rw [ite_eq_right hj, zero_mul, abs_zero]
  exact mul_nonneg ((abs_nonneg _).trans (hb 0)) h

/-- The unit record omits the pre-reset seed draws charged by the envelope. -/
theorem resetRecord_one_le (n b k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) :
    resetRecord S n b k a ω (fun _ => 1) ≤ resetRecordCount S n b k a ω := by
  apply (le_abs_self _).trans
  simpa only [one_mul] using resetRecord_bound S n b k a ω (fun _ => abs_one.le)

theorem resetLive_bound (n b k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n)
    {f : Point d → ℝ} {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    |resetLive S n b k a ω f| ≤ C * resetLiveCount S n b k a ω := by
  unfold resetLive resetLiveCount
  rw [Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  refine Finset.sum_le_sum fun i _ => ?_
  split <;> simp [hb]


theorem resetRecord_self (n b : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) (f : Point d → ℝ) :
    resetRecord S n b b a ω f = f (S.live n ω b a) := by
  rw [resetRecord_eq_live_add_deleted S n b b le_rfl,resetLive_self]
  simp

theorem measurable_resetRecord (n b k : ℕ) (hk : b ≤ k) (a : Label n)
    {f : Point d → ℝ} (hf : Measurable f) :
    Measurable[deletionSigma M.toSamplerData n k] (fun ω => resetRecord S n b k a ω f) := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [resetRecord_self]
    exact hf.comp ((measurable_pi_apply a).comp (S.measurable_live_deletionHistory n b))
  | succ k hk ih =>
    simp only [resetRecord_succ S n b k hk]
    exact ((ih.mono (deletionSigma_le_completed_succ M.toSamplerData n k) le_rfl).add
      ((measurable_resetIncrement S n b k a).mul (hf.comp (familyBirth_measurable S n k)))).mono
      (completed_le_deletionSigma M.toSamplerData n (k+1)) le_rfl

theorem measurable_resetRecord_full (n b k : ℕ) (a : Label n) {f : Point d → ℝ} (hf : Measurable f) :
    Measurable (fun ω => resetRecord S n b k a ω f) := by
  refine (hf.comp ((measurable_pi_apply a).comp (S.measurable_live n b))).add
    (Finset.measurable_fun_sum _ fun j _ => ?_)
  by_cases h : b ≤ j
  · simp only [ite_eq_left h]
    exact ((measurable_resetIncrement S n b j a).mul (hf.comp (familyBirth_measurable S n j))).mono
      ((completedFiltration M.toSamplerData n).le _) le_rfl
  · simp only [ite_eq_right h,zero_mul]
    exact measurable_const

end ParticleReview
