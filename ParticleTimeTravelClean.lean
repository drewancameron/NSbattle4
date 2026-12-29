module

public import ParticleTimeTravelExceptionalDefs
public import ParticleTimeTravelTally
import RecordTies
import CutoffDynamics

/-! # The clean part of an ordinary epoch

New records are tested at birth. The original highest likelihood
can reappear through exact copies, which keep the original location.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling NestedSampling.ProofPlan
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {n : ℕ}

def timeTravelBad (α : ℝ) (n j : ℕ) (ω : Noise M.toSamplerData n) :=
  timeTravelEscape M α M.T (highest M n ω j)

def timeTravelClean (α : ℝ) (n j k : ℕ) :=
  {ω | ∀ t < k, birth M.toSamplerData n ω (j+t+1) ∉ timeTravelBad M α n j ω}

theorem measurable_timeTravelBad (α : ℝ) (n j : ℕ) :
    MeasurableSet[(completedFiltration M.toSamplerData n j).prod inferInstance]
      {p : Noise M.toSamplerData n × Point d | p.2 ∈ timeTravelBad M α n j p.1} := by
  let : MeasurableSpace (Noise M.toSamplerData n) := completedFiltration M.toSamplerData n j
  have h : Measurable (fun ω => highest M n ω j) := measurable_timeTravelHighest M n j
  exact (measurableSet_lt (h.comp measurable_fst)
    (M.toSamplerData.likelihood_measurable.comp measurable_snd)).inter
    ((measurableSet_timeTravelH M α M.T).compl.preimage measurable_snd)

theorem measurable_timeTravelClean (α : ℝ) (n j k : ℕ) :
    MeasurableSet[completedFiltration M.toSamplerData n (j+k)] (timeTravelClean M α n j k) := by
  let D := M.toSamplerData
  let F := completedFiltration D n
  unfold timeTravelClean
  simp only [ofPred_forall]
  refine MeasurableSet.iInter fun t => MeasurableSet.iInter fun ht => ?_
  have hh := (measurable_timeTravelHighest M n j).mono
    (F.mono (Nat.le_add_right j k)) le_rfl
  have h1 := (measurable_birth_at_completion D n (j+t)).mono
    (F.mono (show j+t+1 ≤ j+k by omega)) le_rfl
  exact ((measurableSet_lt hh (D.likelihood_measurable.comp h1)).inter
    ((measurableSet_timeTravelH M α M.T).compl.preimage h1)).compl

theorem timeTravelClean_anti (α : ℝ) (n j : ℕ) :
    Antitone (timeTravelClean M α n j) :=
  fun _ _ h _ hw t ht => hw t (ht.trans_le h)

theorem time_travel_rising (ω : Noise M.toSamplerData n) (i : Label n) :
    Monotone fun j => M.likelihood (live M.toSamplerData n ω j i) := by
  apply monotone_nat_of_le_succ
  intro j
  let D := M.toSamplerData
  by_cases h : i = victim D (live D n ω j) (ω.2 j).1
  · rw [h,live,Function.update_self]
    exact likelihood_deleted_le_birth D n ω j
  rw [live,Function.update_of_ne h]

theorem time_travel_top (ω : Noise M.toSamplerData n) (j k : ℕ) :
    let X := live M.toSamplerData n ω (j+k)
    let v := victim M.toSamplerData X (ω.2 (j+k)).1
    ∃ i, i ≠ v ∧ highest M n ω j ≤ M.likelihood (X i) := by
  intro X v
  obtain ⟨a,_,ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i => M.likelihood (live M.toSamplerData n ω j i))
  have h : highest M n ω j ≤ M.likelihood (X a) :=
    ha.trans_le (time_travel_rising M ω a (Nat.le_add_right j k))
  by_cases he : a = v
  · rw [he] at h
    exact ⟨v.succAbove 0,Fin.succAbove_ne v 0,
      h.trans (victim_min M.toSamplerData X (ω.2 (j+k)).1 _)⟩
  exact ⟨a,he,h⟩

theorem time_travel_strict {α : ℝ} {j k : ℕ} {ω : Noise M.toSamplerData n}
    (hc : ω ∈ timeTravelClean M α n j k) (i : Label n)
    (h : highest M n ω j < M.likelihood (live M.toSamplerData n ω (j+k) i)) :
    live M.toSamplerData n ω (j+k) i ∈ timeTravelH M α M.T := by
  let D := M.toSamplerData
  induction k with
  | zero => exact (h.not_ge (Finset.le_sup' (fun a => M.likelihood (live D n ω j a))
      (Finset.mem_univ i))).elim
  | succ k ih =>
    rw [Nat.add_succ] at h ⊢
    by_cases hv : i = victim D (live D n ω (j+k)) (ω.2 (j+k)).1
    · rw [hv,live,Function.update_self] at h ⊢
      exact by_contra fun hn => hc k (Nat.lt_succ_self k) ⟨h,hn⟩
    rw [live,Function.update_of_ne hv] at h ⊢
    exact ih (timeTravelClean_anti M α n j (Nat.le_succ k) hc) h

theorem time_travel_clean {α η : ℝ} (n j : ℕ) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, ω ∉ timeTravelExceptional M α η n j →
      ∀ k, ω ∈ timeTravelClean M α n j k → ∀ i,
        highest M n ω j ≤ M.likelihood (live M.toSamplerData n ω (j+k) i) →
        live M.toSamplerData n ω (j+k) i ∈ timeTravelH M α M.T := by
  filter_upwards [ae_injOn_mass_recordedSites M n] with ω hinj
  intro ho k hw i hi
  let D := M.toSamplerData
  have hmono : Monotone (recordedSites D n ω) := by
    apply monotone_nat_of_le_succ
    intro l
    rw [recordedSites_succ]
    exact subset_insert ..
  rcases hi.eq_or_lt with he|ht
  · obtain ⟨a,_,ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i => M.likelihood (live D n ω j i))
    have he' := he.symm.trans ha
    have hx : live D n ω (j+k) i = live D n ω j a := by
      refine hinj (j+k) (live_mem_recordedSites D n ω (j+k) i)
        (hmono (Nat.le_add_right j k) (live_mem_recordedSites D n ω j a)) ?_
      apply le_antisymm <;> apply le_of_not_gt
      · exact fun h => ((M.likelihood_lt_iff_mass_lt _ _).mpr h).ne he'
      · exact fun h => ((M.likelihood_lt_iff_mass_lt _ _).mpr h).ne he'.symm
    rw [hx]
    exact (time_travel_ordinary M ho).1 a ha.symm
  exact time_travel_strict M hw i ht

end ParticleReview.Shrinking
