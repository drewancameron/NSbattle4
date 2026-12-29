module

public import ParticleGrowingRecords

/-! # Strict historical rank and the selected ties at arbitrary widths

G2T.6 at the Kth largest mass. The strict historical count must
exceed N-K to certify that the next threshold falls below a test
level. The boundary includes only the tied labels that survive.
-/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Set
namespace ParticleReview.Growing
variable {d n : ℕ} {M : Model d} (S : RefreshSchedule M) (k : Width n) (ω : Noise M k) (j : ℕ)

def surviving (f : Point d → ℝ) :=
  let X := live S k ω j
  (∑ i, f (X (survivor M k X (ω.2 j).1 i))) / population n

def boundary (f : Point d → ℝ) :=
  surviving S k ω j (fun x => if M.mass x = threshold S k ω j then f x else 0)

theorem threshold_mem : threshold S k ω j ∈ Icc (0:ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg, (M.mass_lt_one _).le⟩

theorem surviving_one : surviving S k ω j (fun _ => 1) = 1 - fraction k := by
  simp [surviving, Pool, survivor_fraction]

theorem record_cut_eq_surviving {a : ℝ} (ha : a ≤ threshold S k ω j) (f : Point d → ℝ) :
    recordMean S k ω j (cutTest M a f) = surviving S k ω j (cutTest M a f) := by
  have hN : population n ≠ 0 := by unfold population; positivity
  rw [surviving, eq_div_iff hN, mul_comm, record_partition]
  have hz (l : ℕ) (hl : l ∈ Finset.range (j+1)) :
      (∑ i, cutTest M a f (deleted S k ω (l+1) i)) = 0 := by
    have hq := ha.trans (antitone_threshold S k ω (Nat.le_of_lt_succ (Finset.mem_range.mp hl)))
    apply Finset.sum_eq_zero
    intro i _
    have h₁ : a ≤ M.mass (deleted S k ω (l+1) i) :=
      hq.trans (cut_le_victim M k (live S k ω l) (ω.2 l).1 i)
    rw [cutTest, ite_eq_right h₁.not_gt]
  rw [Finset.sum_eq_zero hz, add_zero]

theorem surviving_eq_record_add_boundary (f : Point d → ℝ) :
    surviving S k ω j f =
      recordMean S k ω j (cutTest M (threshold S k ω j) f) + boundary S k ω j f := by
  rw [record_cut_eq_surviving S k ω j le_rfl, boundary]
  unfold surviving
  dsimp only
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have h : M.mass (live S k ω j (survivor M k (live S k ω j) (ω.2 j).1 i)) ≤
      threshold S k ω j := mass_survivor_le_cut M k _ _ _
  rcases h.lt_or_eq with h | h
  · simp [cutTest, h, h.ne]
  · simp [cutTest, h]

theorem boundary_one :
    boundary S k ω j (fun _ => 1) =
      1 - fraction k - recordMean S k ω j (cutTest M (threshold S k ω j) (fun _ => 1)) := by
  rw [← surviving_one S k ω j, surviving_eq_record_add_boundary, add_sub_cancel_left]

theorem abs_boundary_le {f : Point d → ℝ} {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    |boundary S k ω j f| ≤ recordMean S k ω j
      ({x | M.mass x = threshold S k ω j}.indicator (1 : Point d → ℝ)) * C := by
  let g := {x | M.mass x = threshold S k ω j}.indicator (1 : Point d → ℝ)
  have hg : 0 ≤ g := indicator_nonneg fun _ _ => zero_le_one
  have hN : 0 < population n := by unfold population; positivity
  have hle : surviving S k ω j g ≤ recordMean S k ω j g := by
    rw [surviving, div_le_iff₀ hN, mul_comm]
    exact survivorSum_le_record S k ω j hg
  apply le_trans _ (mul_le_mul_of_nonneg_right hle ((abs_nonneg _).trans (hb 0)))
  unfold boundary surviving
  dsimp only
  rw [abs_div, abs_of_pos hN, div_mul_eq_mul_div, Finset.sum_mul]
  apply div_le_div_of_nonneg_right _ hN.le
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  let x := live S k ω j (survivor M k (live S k ω j) (ω.2 j).1 i)
  change |if M.mass x = threshold S k ω j then f x else 0| ≤ g x * C
  by_cases h : M.mass x = threshold S k ω j <;> simp [g, h, hb]

/-- Every strict historical count above the survivor count includes a
deleted label. In the reverse direction the final victim supplies one
extra label, including when the boundary has ties. -/
theorem strict_rank (a : ℝ) :
    1 - fraction k < recordMean S k ω j (cutTest M a (fun _ => 1)) ↔
      threshold S k ω j < a := by
  let X := live S k ω j
  let o := (ω.2 j).1
  let g := cutTest M a (fun _ => 1)
  have hN : 0 < population n := by unfold population; positivity
  constructor
  · intro h
    by_contra! ha
    rw [record_cut_eq_surviving S k ω j ha, ← surviving_one S k ω j] at h
    exact h.not_ge (div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => by
      unfold cutTest
      split <;> norm_num) hN.le)
  · intro h
    have hs (i) : g (X (survivor M k X o i)) = 1 :=
      ite_eq_left ((mass_survivor_le_cut M k X o i).trans_lt h)
    have h₂ : g (deleted S k ω (j+1) (Fin.last k.val)) = 1 := ite_eq_left h
    have hn (x) : 0 ≤ g x := by unfold g cutTest; split <;> norm_num
    rw [← surviving_one S k ω j, surviving, div_lt_iff₀ hN, mul_comm, record_partition]
    change (∑ _ : Pool k, (1:ℝ)) < (∑ i, g (X (survivor M k X o i))) +
      ∑ l ∈ Finset.range (j+1), ∑ a, g (deleted S k ω (l+1) a)
    simp only [hs]
    apply lt_add_of_pos_right
    apply Finset.sum_pos' (fun _ _ => Finset.sum_nonneg (fun _ _ => hn _))
    refine ⟨j,Finset.mem_range.mpr (Nat.lt_succ_self j),?_⟩
    exact Finset.sum_pos' (fun _ _ => hn _)
      ⟨Fin.last k.val,Finset.mem_univ _,h₂.symm ▸ zero_lt_one⟩

end ParticleReview.Growing
