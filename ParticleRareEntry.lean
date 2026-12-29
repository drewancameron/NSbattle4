module

public import ParticleRareHistory
public import InitialCutoff
public import CutoffFluctuationMoment

/-! # First entry into a rare mass region

Entry includes equality and can occur before the first deletion. The time
is assigned zero on a miss, so an event at a specified index always retains
the condition that entry actually occurs. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Rare
variable {d : ℕ} (M : Model d) (n : ℕ) (b : ℝ)

def reached : Set (Noise M.toSamplerData n) := {ω | ∃ k, currentMass M n ω k ≤ r b}

open Classical in
def first (ω : Noise M.toSamplerData n) : ℕ :=
  if h : ω ∈ reached M n b then Nat.find h else 0

theorem measurable_reached : MeasurableSet (reached M n b) := by
  rw [reached, ofPred_exists]
  exact MeasurableSet.iUnion fun k => measurableSet_le (measurable_currentMass M n k) measurable_const

theorem measurable_first : Measurable (first M n b) := by
  classical
  have hm : Measurable (fun ω : reached M n b => Nat.find ω.2) := by
    apply measurable_find
    exact fun k => measurable_subtype_coe
      (measurableSet_le (measurable_currentMass M n k) measurable_const)
  exact Measurable.dite hm measurable_const (measurable_reached M n b)

theorem first_le (ω : Noise M.toSamplerData n) (h : ω ∈ reached M n b) :
    currentMass M n ω (first M n b ω) ≤ r b := by
  rw [first, dite_eq_left h]
  exact Nat.find_spec h

theorem currentMass_completed (k : ℕ) :
    Measurable[completedFiltration M.toSamplerData n k] (fun ω => currentMass M n ω k) := by
  have hX := live_completed M.toSamplerData n k
  let : MeasurableSpace (Noise M.toSamplerData n) := completedFiltration M.toSamplerData n k
  let f (i : Label n) (ω : Noise M.toSamplerData n) :=
    M.mass (live M.toSamplerData n ω k i)
  have hf (i : Label n) : Measurable (f i) :=
    M.measurable_mass.comp ((measurable_pi_apply i).comp hX)
  convert Finset.measurable_sup' Finset.univ_nonempty (fun i _ => hf i) using 1
  ext ω
  exact (Finset.sup'_apply Finset.univ_nonempty f ω).symm

/-- The entry event at k is known before the next order or attempts are drawn. -/
theorem first_known (k : ℕ) :
    MeasurableSet[completedFiltration M.toSamplerData n k]
      (reached M n b ∩ {ω | first M n b ω = k}) := by
  classical
  let A (j : ℕ) := {ω | currentMass M n ω j ≤ r b}
  have he : reached M n b ∩ {ω | first M n b ω = k} =
      A k ∩ ⋂ j : Fin k, (A j)ᶜ := by
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq, mem_iInter, mem_compl_iff, A]
    constructor
    · rintro ⟨h,hk⟩
      rw [first, dite_eq_left h] at hk
      exact ⟨hk ▸ Nat.find_spec h, fun j => Nat.find_min h (hk.symm ▸ j.isLt)⟩
    · rintro ⟨hk,hj⟩
      have h : ω ∈ reached M n b := ⟨k,hk⟩
      refine ⟨h, ?_⟩
      rw [first, dite_eq_left h]
      exact le_antisymm (Nat.find_min' h hk)
        (le_of_not_gt fun hlt => hj ⟨_,hlt⟩ (Nat.find_spec h))
  rw [he]
  have hm (j : ℕ) (hj : j ≤ k) : MeasurableSet[completedFiltration M.toSamplerData n k] (A j) :=
    measurableSet_le ((currentMass_completed M n j).mono
      ((completedFiltration M.toSamplerData n).mono hj) le_rfl) measurable_const
  exact (hm k le_rfl).inter (MeasurableSet.iInter fun j : Fin k => (hm j j.isLt.le).compl)

/-- The entire initial cloud can already be inside the region. -/
theorem reached_lower : min (r b) 1 ^ (n + 2) ≤ (runLaw M.toSamplerData n).real (reached M n b) := by
  have ha : min (r b) 1 ∈ Icc (0:ℝ) 1 :=
    ⟨le_min (Real.exp_pos _).le zero_le_one, min_le_right _ _⟩
  rw [← runLaw_real_currentMass_zero_le M n ha]
  exact measureReal_mono fun ω h => ⟨0, le_trans h (min_le_left _ _)⟩

theorem reached_pos : 0 < (runLaw M.toSamplerData n).real (reached M n b) :=
  (pow_pos (lt_min (Real.exp_pos _) zero_lt_one) _).trans_le (reached_lower M n b)

end ParticleReview.Rare
