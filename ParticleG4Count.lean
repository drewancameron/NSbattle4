module

public import ParticleG4Reset

/-! # G4. An envelope for reset histories

The family of the chosen survivor passes to the child irrespective of the
outcome of its attempts. Counts distinguish current labels from all records.
The filtration at event k+1 first reveals the order, then the parent and moves.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- The pre-event family for each possible seed code, with the victim omitted. -/
def resetSurvivorFamily (n b k : ℕ) (ω : Noise M.toSamplerData n) (j : Fin (n+1)) : Label n :=
  resetFamily S n ω b k ((victimLabel S n k ω).succAbove j)

def resetIncrement (n b k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) : ℝ :=
  if resetFamily S n ω b k (parentLabel S n k ω) = a then 1 else 0

def resetSurvivorCount (n b k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) : ℝ :=
  ∑ j : Fin (n+1), if resetSurvivorFamily S n b k ω j = a then 1 else 0

def resetLiveCount (n b k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) : ℝ :=
  ∑ i : Label n, if resetFamily S n ω b k i = a then 1 else 0

/-- One founder plus births through k. The envelope also charges pre-reset
draws to their seed slots. Only the actual post-reset births enter the marked record. -/
def resetRecordCount (n b k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) : ℝ :=
  1 + ∑ j ∈ Finset.range k, resetIncrement S n b j a ω

theorem measurable_resetSurvivorFamily (n b k : ℕ) :
    Measurable[deletionSigma M.toSamplerData n k] (resetSurvivorFamily S n b k) := by
  have ha := (measurable_resetFamily S n b k).mono (completed_le_deletionSigma M.toSamplerData n k) le_rfl
  exact (measurable_of_countable (fun p : (Label n → Label n) × Label n =>
    fun j : Fin (n+1) => p.1 (p.2.succAbove j))).comp (ha.prodMk (measurable_victimLabel S n k))

theorem measurable_resetIncrement (n b k : ℕ) (a : Label n) :
    Measurable[completedFiltration M.toSamplerData n (k+1)] (resetIncrement S n b k a) := by
  have ha := (measurable_resetFamily S n b k).mono ((completedFiltration M.toSamplerData n).mono k.le_succ) le_rfl
  exact (measurable_of_countable (fun p : (Label n → Label n) × Label n =>
    if p.1 p.2 = a then (1 : ℝ) else 0)).comp (ha.prodMk (measurable_parentLabel S n k))

theorem measurable_resetRecordCount (n b k : ℕ) (a : Label n) :
    Measurable[completedFiltration M.toSamplerData n k] (resetRecordCount S n b k a) := by
  refine Measurable.const_add (Finset.measurable_fun_sum _ fun j hj => ?_) _
  exact (measurable_resetIncrement S n b j a).mono
    ((completedFiltration M.toSamplerData n).mono (Finset.mem_range.mp hj)) le_rfl

theorem measurable_resetLiveCount (n b k : ℕ) (a : Label n) :
    Measurable[completedFiltration M.toSamplerData n k] (resetLiveCount S n b k a) := by
  exact (measurable_of_countable (fun x : Label n → Label n =>
    ∑ j : Label n, if x j = a then (1 : ℝ) else 0)).comp (measurable_resetFamily S n b k)

theorem resetIncrement_bounds (n b k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) :
    resetIncrement S n b k a ω ∈ Icc (0:ℝ) 1 := by
  unfold resetIncrement
  split <;> norm_num

theorem resetRecordCount_bounds (n b k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) :
    resetRecordCount S n b k a ω ∈ Icc 1 (1+k : ℝ) := by
  constructor
  · exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => (resetIncrement_bounds S n b j a ω).1)
  · apply add_le_add le_rfl
    simpa using Finset.sum_le_sum (s := Finset.range k) (fun j _ => (resetIncrement_bounds S n b j a ω).2)

theorem resetRecordCount_succ (n b k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) :
    resetRecordCount S n b (k+1) a ω = resetRecordCount S n b k a ω + resetIncrement S n b k a ω := by
  simp only [resetRecordCount,Finset.sum_range_succ,add_assoc]

theorem resetLiveCount_eq (n b k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) :
    resetLiveCount S n b k a ω =
      (if resetFamily S n ω b k (victimLabel S n k ω) = a then 1 else 0) + resetSurvivorCount S n b k a ω :=
  Fin.sum_univ_succAbove (fun i => if resetFamily S n ω b k i = a then (1:ℝ) else 0) (victimLabel S n k ω)

theorem resetLiveCount_succ (n b k : ℕ) (hb : b ≤ k) (a : Label n) (ω : Noise M.toSamplerData n) :
    resetLiveCount S n b (k+1) a ω = resetIncrement S n b k a ω + resetSurvivorCount S n b k a ω := by
  let i := victimLabel S n k ω
  have he : resetFamily S n ω b (k+1) =
      Function.update (resetFamily S n ω b k) i (resetFamily S n ω b k (parentLabel S n k ω)) := resetFamily_succ S n ω hb
  rw [resetLiveCount,Fin.sum_univ_succAbove _ i,he,Function.update_self]
  simp only [Function.update_of_ne (Fin.succAbove_ne _ _)]
  rfl

theorem resetSurvivorCount_le_live (n b k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) :
    resetSurvivorCount S n b k a ω ≤ resetLiveCount S n b k a ω := by
  rw [resetLiveCount_eq]
  exact le_add_of_nonneg_left (by split <;> norm_num)

theorem resetLiveCount_le_record (n b k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) :
    resetLiveCount S n b k a ω ≤ resetRecordCount S n b k a ω := by
  induction k with
  | zero =>
    rw [resetLiveCount,Finset.sum_eq_single a]
    · simp [resetFamily,resetRecordCount]
    · intro i _ hi; simp [resetFamily,hi]
    · simp
  | succ k ih =>
    by_cases hb : b ≤ k
    · rw [resetLiveCount_succ S n b k hb, resetRecordCount_succ,add_comm]
      exact add_le_add ((resetSurvivorCount_le_live S n b k a ω).trans ih) le_rfl
    · have h : resetLiveCount S n b (k+1) a ω = 1 := by
        simp [resetLiveCount,resetFamily_of_le S n ω (show k+1 ≤ b by omega)]
      exact h.trans_le (resetRecordCount_bounds S n b _ a ω).1

theorem sum_resetLiveCount (n b k : ℕ) (ω : Noise M.toSamplerData n) :
    ∑ a, resetLiveCount S n b k a ω = population n := by
  unfold resetLiveCount
  rw [Finset.sum_comm]
  simp [Label,population]

theorem sum_resetRecordCount (n b k : ℕ) (ω : Noise M.toSamplerData n) :
    ∑ a, resetRecordCount S n b k a ω = population n + k := by
  unfold resetRecordCount
  rw [Finset.sum_add_distrib,Finset.sum_comm]
  simp [resetIncrement,Label,population]

theorem resetRecordCount_mono (n b : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) :
    Monotone fun k => resetRecordCount S n b k a ω := by
  apply monotone_nat_of_le_succ
  intro k
  rw [resetRecordCount_succ]
  exact le_add_of_nonneg_right (resetIncrement_bounds S n b k a ω).1

end ParticleReview
