module

public import ParticlePoolReports

/-! # Deterministic readouts through a common strict hit -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Slice
open Location
variable {E : Type*} {n k : ℕ} {z L u : E → ℝ} {U δ : ℝ} {P Q : History E n}

theorem total_nonneg (h0 : ∀ x, 0 ≤ L x) (z : E → ℝ) (P : History E n) (k : ℕ) :
    0 ≤ History.total z L n k P :=
  add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (eventWeight_succ_pos n i).le (h0 _))
    (mul_nonneg (Real.exp_pos _).le
      (div_nonneg (Finset.sum_nonneg fun _ _ => h0 _) (by positivity)))

private theorem total_dom (hu : ∀ x, |u x| ≤ U * L x) (z : E → ℝ) (P : History E n) (k : ℕ) :
    |History.total z u n k P| ≤ U * History.total z L n k P := by
  unfold History.total History.deadSum History.liveMean
  rw [mul_add]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_pos (eventWeight_succ_pos n i), mul_left_comm U]
    exact mul_le_mul_of_nonneg_left (hu _) (eventWeight_succ_pos n i).le
  · have hr : 0 < remainingWeight n k := Real.exp_pos _
    rw [abs_mul, abs_of_pos hr, abs_div, abs_of_pos (by positivity : (0:ℝ) < n + 2),
      mul_left_comm U, ← mul_div_assoc U, Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => hu _))
      (by positivity)) hr.le

theorem total_bound (bu : ∀ x, |u x| ≤ U) (z : E → ℝ) (P : History E n) (k : ℕ) :
    |History.total z u n k P| ≤ U := by
  have he : History.liveMean (fun _ => 1) n k P = 1 := by
    simp [History.liveMean, Label, div_self (by positivity : (n+2:ℝ) ≠ 0)]
  have ht : History.total z (fun _ => 1) n k P = 1 := by
    simp [History.total, History.deadSum, he, sum_eventWeight]
  exact (total_dom (L := fun _ => 1) (U := U) (fun x => by simpa using bu x) z P k).trans_eq
    (by rw [ht,mul_one])

theorem posterior_bound (h0 : ∀ x, 0 ≤ L x) (bu : ∀ x, |u x| ≤ U)
    (z : E → ℝ) (P : History E n) (k : ℕ) :
    |History.posterior z L u n k P| ≤ U := by
  unfold History.posterior
  split
  · rw [abs_zero]
    exact (abs_nonneg _).trans (bu ((P k).1 0))
  next hn =>
    have hp := (total_nonneg h0 z P k).lt_of_ne (Ne.symm hn)
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
    apply total_dom
    intro x
    rw [abs_mul, abs_of_nonneg (h0 x), mul_comm U]
    exact mul_le_mul_of_nonneg_left (bu x) (h0 x)

def Through (P Q : History E n) (k : ℕ) : Prop := ∀ i ≤ k, P i = Q i

theorem Through.mono (h : Through P Q k) {j : ℕ} (hj : j ≤ k) :
    Through P Q j := fun i hi => h i (hi.trans hj)

theorem Through.live (h : Through P Q k) (u : E → ℝ) :
    History.liveMean u n k P = History.liveMean u n k Q := by
  simp only [History.liveMean,h k le_rfl]

theorem Through.dead (h : Through P Q k) (z u : E → ℝ) :
    History.deadSum z u n k P = History.deadSum z u n k Q := by
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [h i (Finset.mem_range.mp hi).le]

theorem Through.total (h : Through P Q k) (z u : E → ℝ) :
    History.total z u n k P = History.total z u n k Q := by
  rw [History.total, History.total, h.live, h.dead]

theorem Through.posterior (h : Through P Q k) (z L u : E → ℝ) :
    History.posterior z L u n k P = History.posterior z L u n k Q := by
  simp only [History.posterior, h.total]

theorem Through.gap (h : Through P Q k) (z L : E → ℝ) (δ : ℝ) :
    History.gap z L δ n k P = History.gap z L δ n k Q := by
  rw [History.gap, History.gap, h.live, h.dead]

private theorem first_spec (hk : 1 ≤ k) (hg : History.gap z L δ n k P < 0) :
    let j := History.index z L δ n P
    1 ≤ j ∧ j ≤ k ∧ History.gap z L δ n j P < 0 := by
  classical
  have he : ∃ j, 1 ≤ j ∧ History.gap z L δ n j P < 0 := ⟨k,hk,hg⟩
  simp only [History.index, dite_eq_left he]
  exact ⟨(Nat.find_spec he).1,Nat.find_min' he ⟨hk,hg⟩,(Nat.find_spec he).2⟩

theorem Through.index (h : Through P Q k) (hk : 1 ≤ k) (hg : History.gap z L δ n k P < 0) :
    History.index z L δ n P = History.index z L δ n Q ∧ History.index z L δ n P ≤ k := by
  obtain ⟨hi,hik,hig⟩ := first_spec hk hg
  have hh : History.gap z L δ n k Q < 0 := by rwa [← h.gap]
  obtain ⟨hj,hjk,hjg⟩ := first_spec hk hh
  rw [← (h.mono hjk).gap] at hjg
  rw [(h.mono hik).gap] at hig
  exact ⟨le_antisymm (first_spec hj hjg).2.1 (first_spec hi hig).2.1,hik⟩

private theorem deadline_min (hk : 1 ≤ k) (hg : History.gap z L δ n k P < 0) (b : ℝ) :
    History.deadline z L δ b n P = min (History.index z L δ n P) (completed n b) := by
  let J := (Finset.Icc 1 (completed n b)).filter (fun j => History.gap z L δ n j P < 0)
  change (if h : J.Nonempty then J.min' h else completed n b) = _
  obtain ⟨hi,_,hig⟩ := first_spec hk hg
  have mem (hle : History.index z L δ n P ≤ completed n b) :
      History.index z L δ n P ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi,hle⟩,hig⟩
  split
  next h =>
    obtain ⟨hr,hg'⟩ := Finset.mem_filter.mp (J.min'_mem h)
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hr
    have hle := (first_spec hl hg').2.1
    rw [min_eq_left (hle.trans hu)]
    exact le_antisymm (J.min'_le _ (mem (hle.trans hu))) hle
  next h =>
    exact (min_eq_right (le_of_not_ge fun hle => h ⟨_, mem hle⟩)).symm

theorem Through.deadline (h : Through P Q k) (hk : 1 ≤ k) (hg : History.gap z L δ n k P < 0)
    (b : ℝ) : History.deadline z L δ b n P = History.deadline z L δ b n Q ∧
      History.deadline z L δ b n P ≤ k := by
  have hh : History.gap z L δ n k Q < 0 := by rwa [← h.gap]
  rw [deadline_min hk hg,deadline_min hk hh]
  have hi := h.index hk hg
  exact ⟨congrArg (min · _) hi.1,(min_le_left _ _).trans hi.2⟩

end ParticleReview.Slice
