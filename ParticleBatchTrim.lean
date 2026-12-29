module

public import ParticleBatchRecords

/-! # Strict rank and the selected boundary at two deaths

At batch k+1 the cut is the second largest mass in the live cloud.
It is the first rank beyond the N-2 survivors, so the strict historical
count must *exceed* N-2 to certify that the cut is below a test level.
The boundary counts only the tied labels that actually survived.
-/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Set
namespace ParticleReview.Batch
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) (n : ℕ) (ω : Noise M n) (k : ℕ)

def surviving (f : Point d → ℝ) :=
  let X := live S n ω k
  (∑ i, f (X (survivor M X (ω.2 k).1 i))) / population (n+1)

def boundary (f : Point d → ℝ) :=
  surviving S n ω k (fun x => if M.mass x = threshold S n ω k then f x else 0)

theorem threshold_mem : threshold S n ω k ∈ Icc (0:ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg, (M.mass_lt_one _).le⟩

theorem surviving_one : surviving S n ω k (fun _ => 1) = 1 - fraction n := by
  simp [surviving, survivor_fraction]

theorem record_cut_eq_surviving {a : ℝ} (ha : a ≤ threshold S n ω k) (f : Point d → ℝ) :
    recordMean S n ω k (cutTest M a f) = surviving S n ω k (cutTest M a f) := by
  have hN : population (n+1) ≠ 0 := by unfold population; positivity
  rw [surviving, eq_div_iff hN, mul_comm, record_partition]
  have hz (j : ℕ) (hj : j ∈ Finset.range (k+1)) :
      cutTest M a f (deleted S n ω (j+1)).1 + cutTest M a f (deleted S n ω (j+1)).2 = 0 := by
    have hq := ha.trans (antitone_threshold S n ω (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    have h₁ : a ≤ M.mass (deleted S n ω (j+1)).1 :=
      hq.trans (cut_le_first M (live S n ω j) (ω.2 j).1)
    have h₂ : a ≤ M.mass (deleted S n ω (j+1)).2 := hq
    rw [cutTest, cutTest, ite_eq_right h₁.not_gt, ite_eq_right h₂.not_gt, add_zero]
  rw [Finset.sum_eq_zero hz, add_zero]

theorem surviving_eq_record_add_boundary (f : Point d → ℝ) :
    surviving S n ω k f =
      recordMean S n ω k (cutTest M (threshold S n ω k) f) + boundary S n ω k f := by
  rw [record_cut_eq_surviving S n ω k le_rfl, boundary]
  unfold surviving
  dsimp only
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have h : M.mass (live S n ω k (survivor M (live S n ω k) (ω.2 k).1 i)) ≤
      threshold S n ω k := mass_survivor_le_cut M _ _ _
  rcases h.lt_or_eq with h | h
  · simp [cutTest, h, h.ne]
  · simp [cutTest, h]

theorem boundary_one :
    boundary S n ω k (fun _ => 1) =
      1 - fraction n - recordMean S n ω k (cutTest M (threshold S n ω k) (fun _ => 1)) := by
  rw [← surviving_one S n ω k, surviving_eq_record_add_boundary, add_sub_cancel_left]

theorem abs_boundary_le {f : Point d → ℝ} {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    |boundary S n ω k f| ≤ recordMean S n ω k
      ({x | M.mass x = threshold S n ω k}.indicator (1 : Point d → ℝ)) * C := by
  let g := {x | M.mass x = threshold S n ω k}.indicator (1 : Point d → ℝ)
  have hg : 0 ≤ g := indicator_nonneg fun _ _ => zero_le_one
  have hN : 0 < population (n+1) := by unfold population; positivity
  have hle : surviving S n ω k g ≤ recordMean S n ω k g := by
    rw [surviving, div_le_iff₀ hN, mul_comm]
    exact survivorSum_le_record S n ω k hg
  apply le_trans _ (mul_le_mul_of_nonneg_right hle ((abs_nonneg _).trans (hb 0)))
  unfold boundary surviving
  dsimp only
  rw [abs_div, abs_of_pos hN, div_mul_eq_mul_div, Finset.sum_mul]
  apply div_le_div_of_nonneg_right _ hN.le
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  let x := live S n ω k (survivor M (live S n ω k) (ω.2 k).1 i)
  change |if M.mass x = threshold S n ω k then f x else 0| ≤ g x * C
  by_cases h : M.mass x = threshold S n ω k <;> simp [g, h, hb]

theorem strict_rank (a : ℝ) :
    1 - fraction n < recordMean S n ω k (cutTest M a (fun _ => 1)) ↔
      threshold S n ω k < a := by
  let X := live S n ω k
  let o := (ω.2 k).1
  let g := cutTest M a (fun _ => 1)
  have hN : 0 < population (n+1) := by unfold population; positivity
  constructor
  · intro h
    by_contra! ha
    rw [record_cut_eq_surviving S n ω k ha, ← surviving_one S n ω k] at h
    exact h.not_ge (div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => by
      unfold cutTest
      split <;> norm_num) hN.le)
  · intro h
    have hs (i) : g (X (survivor M X o i)) = 1 :=
      ite_eq_left ((mass_survivor_le_cut M X o i).trans_lt h)
    have h₂ : g (X (second M X o)) = 1 := ite_eq_left h
    have hn (x) : 0 ≤ g x := by unfold g cutTest; split <;> norm_num
    rw [← surviving_one S n ω k, surviving, div_lt_iff₀ hN, mul_comm,
      recordMean_eq_live_add_deleted, partition_sum M X o (fun i => g (live S n ω k i))]
    refine lt_of_lt_of_le ?_ (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
      add_nonneg (hn _) (hn _)))
    change (∑ _ : Fin (n+1), (1:ℝ)) < g (X (first M X o)) + g (X (second M X o)) +
      ∑ i, g (X (survivor M X o i))
    simp only [hs, h₂]
    exact lt_add_of_pos_left _ (add_pos_of_nonneg_of_pos (hn _) zero_lt_one)

end ParticleReview.Batch
