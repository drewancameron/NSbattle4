module

public import ParticleTimeHoldDefs
import ProofPlan

/-! # A block of births at the highest live likelihood forces a strict hit

Each such birth removes one label below the highest likelihood whenever
one remains. From the time the last such label disappears, the subsequent
deletions all have the same likelihood. Their geometric weights alone
suffice for the strict stopping test at the end of a long enough block.
-/

@[expose] public section
noncomputable section
open Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

/-- After a full population of births at the highest likelihood, all live
labels carry the initial maximum through the end of the block, for every
sequence of fresh orders. -/
theorem time_hold_cloud (n j m : ℕ) (ω : Noise M.toSamplerData n)
    (hc : ∀ k < n+2+m,
      M.likelihood (birth M.toSamplerData n ω (j+k+1)) = highest M n ω (j+k)) :
    ∀ l, j+(n+2) ≤ l → l ≤ j+(n+2)+m → ∀ i,
      M.likelihood (live M.toSamplerData n ω l i) = highest M n ω j := by
  let D := M.toSamplerData
  let H := highest M n ω j
  let Y (k : ℕ) (i : Label n) := M.likelihood (live D n ω k i)
  let lows (k : ℕ) := Finset.univ.filter fun i => Y k i < H
  have bound (k : ℕ) (i : Label n) : Y k i ≤ highest M n ω k :=
    Finset.le_sup' (Y k) (Finset.mem_univ i)
  have invariant (t : ℕ) (ht : t ≤ n+2+m) :
      highest M n ω (j+t) = H ∧ (lows (j+t)).card ≤ n+2-t := by
    induction t with
    | zero =>
      refine ⟨rfl, ?_⟩
      simpa only [lows, Nat.add_zero, Nat.sub_zero, Finset.card_univ, Label, Fintype.card_fin] using
        Finset.card_filter_le (s := Finset.univ) (p := fun i => Y j i < H)
    | succ t ih =>
      obtain ⟨hmax, hcard⟩ := ih (by omega)
      let k := j+t
      let v := victim D (live D n ω k) (ω.2 k).1
      have hv : Y (k+1) v = H := by
        unfold Y v
        rw [live, Function.update_self]
        exact (hc t ht).trans hmax
      have hu (i : Label n) (hi : i ≠ v) : Y (k+1) i = Y k i := by
        unfold Y
        rw [live, Function.update_of_ne hi]
      constructor
      · refine le_antisymm (Finset.sup'_le _ _ ?_) (hv.symm.le.trans (bound (k+1) v))
        intro i _
        by_cases hi : i = v
        · exact hi ▸ hv.le
        · exact (hu i hi).le.trans ((bound k i).trans hmax.le)
      · change (lows (k+1)).card ≤ _
        have hs : lows (k+1) ⊆ (lows k).erase v := by
          intro i hi
          have hy := (Finset.mem_filter.mp hi).2
          have hne : i ≠ v := by rintro rfl; exact hy.ne hv
          exact Finset.mem_erase.mpr ⟨hne,
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, (hu i hne) ▸ hy⟩⟩
        by_cases he : (lows (k+1)).Nonempty
        · obtain ⟨i, hi⟩ := he
          have hy := (Finset.mem_filter.mp (Finset.mem_erase.mp (hs hi)).2).2
          have hmin : Y k v ≤ Y k i := ProofPlan.victim_min D (live D n ω k) (ω.2 k).1 i
          have hm : v ∈ lows k := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hmin.trans_lt hy⟩
          apply (Finset.card_le_card hs).trans
          rw [Finset.card_erase_of_mem hm]
          change (lows k).card ≤ _ at hcard
          omega
        · simp [Finset.not_nonempty_iff_eq_empty.mp he]
  intro l hl hu i
  have h := invariant (l-j) (by omega)
  rw [Nat.add_sub_of_le (by omega : j ≤ l)] at h
  have he : lows l = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero
    (h.2.trans (Nat.sub_eq_zero_of_le (by omega : n+2 ≤ l-j)).le))
  refine le_antisymm ((bound l i).trans h.1.le) (le_of_not_gt fun hlt => ?_)
  have hi : i ∈ lows l := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
  simp [he] at hi

/-- A sufficiently long block of births at the maximum guarantees a strict
hit by its last event, regardless of the evidence before the block. -/
theorem time_hold_path (n j m : ℕ) (ω : Noise M.toSamplerData n) {δ : ℝ} (hδ : 0 < δ)
    (hm : exp (-(m:ℝ) / population n) < δ / (1+δ))
    (hc : ∀ k < n+2+m,
      M.likelihood (birth M.toSamplerData n ω (j+k+1)) = highest M n ω (j+k)) :
    stopIndex M.toSamplerData n ω δ ≤ j+(n+2)+m := by
  let D := M.toSamplerData
  let J := j+(n+2)
  let K := J+m
  let H := highest M n ω j
  have hJK : J ≤ K := Nat.le_add_right _ _
  have hH : 0 < H := (show 0 < M.likelihood (live D n ω j 0) from exp_pos _).trans_le
    (Finset.le_sup' (fun i => M.likelihood (live D n ω j i)) (Finset.mem_univ (0 : Label n)))
  have hcloud := time_hold_cloud M n j m ω hc
  have hmean : liveMean D n ω K D.likelihood = H := by
    have ht := hcloud K hJK le_rfl
    change (∑ i, M.likelihood (live M.toSamplerData n ω K i)) / ((n:ℝ)+2) = H
    simp only [ht, Finset.sum_const, Finset.card_univ, Label, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat]
    exact mul_div_cancel_left₀ _ (by positivity)
  have hdead : (remainingWeight n J - remainingWeight n K)*H ≤ deadSum D n ω K := by
    have hsum : (∑ i ∈ Finset.Ico J K, eventWeight n (i+1)) =
        remainingWeight n J - remainingWeight n K := by
      rw [Finset.sum_Ico_eq_sub _ hJK, sum_eventWeight, sum_eventWeight]
      ring
    rw [← hsum, Finset.sum_mul]
    have he : (∑ i ∈ Finset.Ico J K, eventWeight n (i+1)*H) =
        ∑ i ∈ Finset.Ico J K, eventWeight n (i+1)*D.likelihood (deleted D n ω (i+1)) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      obtain ⟨hi, hi'⟩ := Finset.mem_Ico.mp hi
      have hh : D.likelihood (deleted D n ω (i+1)) = H :=
        hcloud i hi hi'.le (victim D (live D n ω i) (ω.2 i).1)
      rw [hh]
    rw [he, Finset.sum_Ico_eq_sub _ hJK]
    exact sub_le_self _ (Finset.sum_nonneg fun i _ =>
      mul_nonneg (eventWeight_succ_pos n i).le (D.likelihood_nonneg _))
  have he : remainingWeight n K = remainingWeight n J * exp (-(m:ℝ) / population n) := by
    unfold K
    rw [remainingWeight, remainingWeight, ← exp_add, Nat.cast_add, population]
    congr 1
    ring
  have hw := mul_lt_mul_of_pos_left ((lt_div_iff₀ (by positivity : 0 < 1+δ)).mp hm)
    (show 0 < remainingWeight n J from exp_pos _)
  have hh : remainingWeight n K < δ * (remainingWeight n J - remainingWeight n K) := by
    rw [he]
    linarith only [hw]
  apply stopIndex_le_of_hit D n ω δ (by omega)
  change remainingWeight n K * liveMean D n ω K D.likelihood < _
  rw [hmean]
  apply (mul_lt_mul_of_pos_right hh hH).trans_le
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hdead hδ.le

end ParticleReview.Shrinking
