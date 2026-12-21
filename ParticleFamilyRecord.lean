module

public import ParticleSeedMoment
public import ParticleClockFit

/-! # Marked records of the initial families

G1, steps 1 and 4. Each founder and each birth contributes once to its
historical family. Only the victim's slot changes. This keeps the surviving
labels at the boundary distinct even when several of them occupy one site.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- The founder's mark plus the marks of this family's births through event k. -/
def familyRecord (n k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) (f : Point d → ℝ) :=
  f (ω.1 a) + ∑ j ∈ Finset.range k, familyIncrement S n j a ω * f (S.birth n ω (j+1))

/-- Live sum after k completed events. -/
def familyLive (n k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) (f : Point d → ℝ) :=
  ∑ i : Label n, (if family S n ω k i = a then (1:ℝ) else 0) * f (S.live n ω k i)

/-- Survivors at event k+1, including ties other than the chosen victim. -/
def familySurvivor (n k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) (f : Point d → ℝ) :=
  ∑ j : Fin (n+1), (if survivorFamily S n k ω j = a then (1:ℝ) else 0) *
    f (S.live n ω k ((victimLabel S n k ω).succAbove j))

theorem familyRecord_zero (n : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) (f : Point d → ℝ) :
    familyRecord S n 0 a ω f = f (ω.1 a) := by simp [familyRecord]

theorem familyLive_zero (n : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) (f : Point d → ℝ) :
    familyLive S n 0 a ω f = f (ω.1 a) := by
  rw [familyLive,Finset.sum_eq_single a]
  · simp [family,RefreshSchedule.live]
  · intro i _ hi; simp [family,hi]
  · simp

theorem familyRecord_one (n k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) :
    familyRecord S n k a ω (fun _ => 1) = familyRecordCount S n k a ω := by
  simp [familyRecord,familyRecordCount]

theorem familyLive_one (n k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) :
    familyLive S n k a ω (fun _ => 1) = familyLiveCount S n k a ω := by
  simp [familyLive,familyLiveCount]

theorem familyRecord_succ (n k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n)
    (f : Point d → ℝ) :
    familyRecord S n (k+1) a ω f = familyRecord S n k a ω f +
      familyIncrement S n k a ω * f (S.birth n ω (k+1)) := by
  simp only [familyRecord,Finset.sum_range_succ,add_assoc]

theorem familyLive_eq (n k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) (f : Point d → ℝ) :
    familyLive S n k a ω f =
      (if family S n ω k (victimLabel S n k ω) = a then (1:ℝ) else 0) *
        f (S.deleted n ω (k+1)) + familySurvivor S n k a ω f :=
  Fin.sum_univ_succAbove (fun i => (if family S n ω k i = a then (1:ℝ) else 0) *
    f (S.live n ω k i)) (victimLabel S n k ω)

theorem familyLive_succ (n k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) (f : Point d → ℝ) :
    familyLive S n (k+1) a ω f =
      familyIncrement S n k a ω * f (S.birth n ω (k+1)) + familySurvivor S n k a ω f := by
  let i := victimLabel S n k ω
  have he : family S n ω (k+1) =
      Function.update (family S n ω k) i (family S n ω k (parentLabel S n k ω)) := rfl
  have hl : S.live n ω (k+1) = Function.update (S.live n ω k) i (S.birth n ω (k+1)) := rfl
  rw [familyLive,Fin.sum_univ_succAbove _ i,he,hl,Function.update_self,Function.update_self]
  simp only [Function.update_of_ne (Fin.succAbove_ne _ _)]
  rfl

theorem familyRecord_eq_live_add_deleted (n k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n)
    (f : Point d → ℝ) :
    familyRecord S n k a ω f = familyLive S n k a ω f +
      ∑ j ∈ Finset.range k, (if family S n ω j (victimLabel S n j ω) = a then (1:ℝ) else 0) *
        f (S.deleted n ω (j+1)) := by
  induction k with
  | zero => simp [familyRecord_zero,familyLive_zero]
  | succ k ih =>
    rw [familyRecord_succ,ih,familyLive_succ,familyLive_eq S n k,Finset.sum_range_succ]
    ring

theorem sum_familyLive (n k : ℕ) (ω : Noise M.toSamplerData n) (f : Point d → ℝ) :
    (∑ a, familyLive S n k a ω f) / population n = S.liveMean n ω k f := by
  unfold familyLive
  rw [Finset.sum_comm]
  simp [ite_mul,RefreshSchedule.liveMean,population]

theorem sum_familyRecord (n k : ℕ) (ω : Noise M.toSamplerData n) (f : Point d → ℝ) :
    (∑ a, familyRecord S n k a ω f) / population n = S.recordMean n ω k f := by
  unfold familyRecord
  rw [Finset.sum_add_distrib,Finset.sum_comm,add_div]
  simp [familyIncrement,ite_mul,RefreshSchedule.recordMean,RefreshSchedule.liveMean,
    RefreshSchedule.live,population]

theorem familyRecord_bound (n k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n)
    {f : Point d → ℝ} {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    |familyRecord S n k a ω f| ≤ C * familyRecordCount S n k a ω := by
  unfold familyRecord familyRecordCount
  rw [mul_add,mul_one,Finset.mul_sum]
  refine (abs_add_le ..).trans (add_le_add (hb _) ((Finset.abs_sum_le_sum_abs ..).trans ?_))
  refine Finset.sum_le_sum fun j _ => ?_
  have h := (familyIncrement_bounds S n j a ω).1
  rw [abs_mul,abs_of_nonneg h,mul_comm]
  exact mul_le_mul_of_nonneg_right (hb _) h

theorem familyLive_bound (n k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n)
    {f : Point d → ℝ} {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    |familyLive S n k a ω f| ≤ C * familyLiveCount S n k a ω := by
  unfold familyLive familyLiveCount
  rw [Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  refine Finset.sum_le_sum fun i _ => ?_
  split <;> simp [hb]

theorem familyBirth_measurable (n k : ℕ) :
    Measurable[completedFiltration M.toSamplerData n (k+1)]
      (fun ω => S.birth n ω (k+1)) := by
  have hX := (S.measurable_live_deletionHistory n k).mono
    (deletionSigma_le_completed_succ M.toSamplerData n k) le_rfl
  have he : Measurable[completedFiltration M.toSamplerData n (k+1)]
      (fun ω : Noise M.toSamplerData n => ω.2 k) :=
    ((measurable_pi_apply (Fin.last k)).comp measurable_snd).comp
      (comap_measurable (completedHistory M.toSamplerData n (k+1)))
  exact @RefreshSchedule.measurable_eventBirth d n M S (Noise M.toSamplerData n)
    (completedFiltration M.toSamplerData n (k+1)) _ _ _ hX he
    ((measurable_victim M.toSamplerData n).comp (hX.prodMk he.fst))

theorem measurable_familyRecord (n k : ℕ) (a : Label n) {f : Point d → ℝ} (hf : Measurable f) :
    Measurable[completedFiltration M.toSamplerData n k] (fun ω => familyRecord S n k a ω f) := by
  have hhist : Measurable[completedFiltration M.toSamplerData n k]
      (completedHistory M.toSamplerData n k) :=
    comap_measurable _
  have hi := (measurable_pi_apply a).comp hhist.fst
  refine (hf.comp hi).add (Finset.measurable_fun_sum _ fun j hj => ?_)
  exact ((measurable_familyIncrement S n j a).mul (hf.comp (familyBirth_measurable S n j))).mono
    ((completedFiltration M.toSamplerData n).mono (Finset.mem_range.mp hj)) le_rfl

theorem measurable_familyLive (n k : ℕ) (a : Label n) {f : Point d → ℝ} (hf : Measurable f) :
    Measurable (fun ω => familyLive S n k a ω f) := by
  have hm := (measurable_family S n k).mono ((completedFiltration M.toSamplerData n).le _) le_rfl
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  exact ((measurable_of_countable (fun g : Label n → Label n =>
    if g i = a then (1:ℝ) else 0)).comp hm).mul
    (hf.comp ((measurable_pi_apply i).comp (S.measurable_live n k)))

end ParticleReview
