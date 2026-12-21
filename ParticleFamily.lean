module

public import ParticleReports

/-! # Initial labels and the seed forest of a refreshment schedule

The family of the chosen survivor passes to the child irrespective of the
outcome of its attempts. Counts distinguish current labels from all records.
The filtration at event k+1 first reveals the order, then the parent and moves.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- The victim label revealed immediately before drawing the parent of event k+1. -/
def victimLabel (n k : ℕ) (ω : Noise M.toSamplerData n) : Label n :=
  victim M.toSamplerData (S.live n ω k) (ω.2 k).1

def parentLabel (n k : ℕ) (ω : Noise M.toSamplerData n) : Label n :=
  (victimLabel S n k ω).succAbove (ω.2 k).2.1

/-- The pre-event family for each possible seed code, with the victim omitted. -/
def survivorFamily (n k : ℕ) (ω : Noise M.toSamplerData n) (j : Fin (n+1)) : Label n :=
  family S n ω k ((victimLabel S n k ω).succAbove j)

def familyIncrement (n k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) : ℝ :=
  if family S n ω k (parentLabel S n k ω) = a then 1 else 0

def familySurvivorCount (n k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) : ℝ :=
  ∑ j : Fin (n+1), if survivorFamily S n k ω j = a then 1 else 0

def familyLiveCount (n k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) : ℝ :=
  ∑ i : Label n, if family S n ω k i = a then 1 else 0

/-- One founder plus all births in that family through k completed events. -/
def familyRecordCount (n k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) : ℝ :=
  1 + ∑ j ∈ Finset.range k, familyIncrement S n j a ω

theorem measurable_victimLabel (n k : ℕ) :
    Measurable[deletionSigma M.toSamplerData n k] (victimLabel S n k) := by
  have ho : Measurable[deletionSigma M.toSamplerData n k]
      (fun ω : Noise M.toSamplerData n => (ω.2 k).1) :=
    measurable_snd.snd.comp (comap_measurable (ProofPlan.deletionHistory M.toSamplerData n k))
  exact (measurable_victim M.toSamplerData n).comp ((S.measurable_live_deletionHistory n k).prodMk ho)

theorem measurable_parentLabel (n k : ℕ) :
    Measurable[completedFiltration M.toSamplerData n (k+1)] (parentLabel S n k) := by
  have he : Measurable[completedFiltration M.toSamplerData n (k+1)]
      (fun ω : Noise M.toSamplerData n => ω.2 k) :=
    ((measurable_pi_apply (Fin.last k)).comp measurable_snd).comp
      (comap_measurable (completedHistory M.toSamplerData n (k+1)))
  have hi := (measurable_victimLabel S n k).mono
    (deletionSigma_le_completed_succ M.toSamplerData n k) le_rfl
  exact (measurable_of_countable (fun p : Label n × Fin (n+1) => p.1.succAbove p.2)).comp
    (hi.prodMk he.snd.fst)

/-- A family is adapted to the completed sampler history, starting from all N labels. -/
theorem measurable_family (n k : ℕ) :
    Measurable[completedFiltration M.toSamplerData n k] (fun ω => family S n ω k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hi := (measurable_victimLabel S n k).mono
      (deletionSigma_le_completed_succ M.toSamplerData n k) le_rfl
    have ha := ih.mono ((completedFiltration M.toSamplerData n).mono k.le_succ) le_rfl
    exact (measurable_of_countable (fun p : (Label n → Label n) × Label n × Label n =>
      Function.update p.1 p.2.1 (p.1 p.2.2))).comp
        (ha.prodMk (hi.prodMk (measurable_parentLabel S n k)))

theorem measurable_survivorFamily (n k : ℕ) :
    Measurable[deletionSigma M.toSamplerData n k] (survivorFamily S n k) := by
  have ha := (measurable_family S n k).mono (completed_le_deletionSigma M.toSamplerData n k) le_rfl
  exact (measurable_of_countable (fun p : (Label n → Label n) × Label n =>
    fun j : Fin (n+1) => p.1 (p.2.succAbove j))).comp (ha.prodMk (measurable_victimLabel S n k))

theorem measurable_familyIncrement (n k : ℕ) (a : Label n) :
    Measurable[completedFiltration M.toSamplerData n (k+1)] (familyIncrement S n k a) := by
  have ha := (measurable_family S n k).mono ((completedFiltration M.toSamplerData n).mono k.le_succ) le_rfl
  exact (measurable_of_countable (fun p : (Label n → Label n) × Label n =>
    if p.1 p.2 = a then (1 : ℝ) else 0)).comp (ha.prodMk (measurable_parentLabel S n k))

theorem measurable_familyRecordCount (n k : ℕ) (a : Label n) :
    Measurable[completedFiltration M.toSamplerData n k] (familyRecordCount S n k a) := by
  refine Measurable.const_add (Finset.measurable_fun_sum _ fun j hj => ?_) _
  exact (measurable_familyIncrement S n j a).mono
    ((completedFiltration M.toSamplerData n).mono (Finset.mem_range.mp hj)) le_rfl

theorem measurable_familyLiveCount (n k : ℕ) (a : Label n) :
    Measurable[completedFiltration M.toSamplerData n k] (familyLiveCount S n k a) := by
  exact (measurable_of_countable (fun x : Label n → Label n =>
    ∑ j : Label n, if x j = a then (1 : ℝ) else 0)).comp (measurable_family S n k)

theorem measurable_clockFit_completed (n : ℕ) (t : ℝ) :
    Measurable[completedFiltration M.toSamplerData n (completed n t)] (fun ω => clockFit S n ω t) := by
  let k := completed n t
  let f (x : Label n → Label n) : ℝ :=
    (∑ a, (((Finset.univ.filter (fun i => x i = a)).card : ℝ) - 1)^2) / population n - k / population n
  exact (measurable_of_countable f).comp (measurable_family S n k)

theorem measurable_clockFit (n : ℕ) (t : ℝ) : Measurable (fun ω => clockFit S n ω t) :=
  (measurable_clockFit_completed S n t).mono ((completedFiltration M.toSamplerData n).le _) le_rfl

theorem familyIncrement_bounds (n k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) :
    familyIncrement S n k a ω ∈ Icc (0:ℝ) 1 := by
  unfold familyIncrement
  split <;> norm_num

theorem familyRecordCount_bounds (n k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) :
    familyRecordCount S n k a ω ∈ Icc 1 (1+k : ℝ) := by
  constructor
  · exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => (familyIncrement_bounds S n j a ω).1)
  · apply add_le_add le_rfl
    simpa using Finset.sum_le_sum (s := Finset.range k) (fun j _ => (familyIncrement_bounds S n j a ω).2)

theorem familyRecordCount_succ (n k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) :
    familyRecordCount S n (k+1) a ω = familyRecordCount S n k a ω + familyIncrement S n k a ω := by
  simp only [familyRecordCount,Finset.sum_range_succ,add_assoc]

theorem familyLiveCount_eq (n k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) :
    familyLiveCount S n k a ω =
      (if family S n ω k (victimLabel S n k ω) = a then 1 else 0) + familySurvivorCount S n k a ω :=
  Fin.sum_univ_succAbove (fun i => if family S n ω k i = a then (1:ℝ) else 0) (victimLabel S n k ω)

theorem familyLiveCount_succ (n k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) :
    familyLiveCount S n (k+1) a ω = familyIncrement S n k a ω + familySurvivorCount S n k a ω := by
  let i := victimLabel S n k ω
  have he : family S n ω (k+1) =
      Function.update (family S n ω k) i (family S n ω k (parentLabel S n k ω)) := rfl
  rw [familyLiveCount,Fin.sum_univ_succAbove _ i,he,Function.update_self]
  simp only [Function.update_of_ne (Fin.succAbove_ne _ _)]
  rfl

theorem familySurvivorCount_le_live (n k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) :
    familySurvivorCount S n k a ω ≤ familyLiveCount S n k a ω := by
  rw [familyLiveCount_eq]
  exact le_add_of_nonneg_left (by split <;> norm_num)

theorem familyLiveCount_le_record (n k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) :
    familyLiveCount S n k a ω ≤ familyRecordCount S n k a ω := by
  induction k with
  | zero =>
    rw [familyLiveCount,Finset.sum_eq_single a]
    · simp [family,familyRecordCount]
    · intro i _ hi; simp [family,hi]
    · simp
  | succ k ih =>
    rw [familyLiveCount_succ, familyRecordCount_succ,add_comm]
    exact add_le_add ((familySurvivorCount_le_live S n k a ω).trans ih) le_rfl

theorem sum_familyLiveCount (n k : ℕ) (ω : Noise M.toSamplerData n) :
    ∑ a, familyLiveCount S n k a ω = population n := by
  unfold familyLiveCount
  rw [Finset.sum_comm]
  simp [Label,population]

theorem sum_familyRecordCount (n k : ℕ) (ω : Noise M.toSamplerData n) :
    ∑ a, familyRecordCount S n k a ω = population n + k := by
  unfold familyRecordCount
  rw [Finset.sum_add_distrib,Finset.sum_comm]
  simp [familyIncrement,Label,population]

/-- The elapsed-time correction uses the number of completed events and the
physical population, including extinct families. -/
theorem clockFit_eq (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) :
    clockFit S n ω t =
      (∑ a, familyLiveCount S n (completed n t) a ω ^ 2) / population n -
        1 - completed n t / population n := by
  let k := completed n t
  have hN : 0 < population n := by unfold population; positivity
  have he (a : Label n) :
      ((Finset.univ.filter (fun i => family S n ω k i = a)).card : ℝ) =
        familyLiveCount S n k a ω := by simp [familyLiveCount]
  have hv : (∑ _ : Label n, (1:ℝ)) = population n := by simp [Label,population]
  have hh (x : ℝ) : (x-1)^2 = x^2 - 2*x + 1 := by ring
  dsimp only [k] at he
  simp only [clockFit, he, hh, Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,sum_familyLiveCount,hv]
  field_simp
  ring

end ParticleReview
