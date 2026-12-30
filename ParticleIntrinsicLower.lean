module

public import ParticleMixDeadline

/-! # A pathwise denominator bound from the initial scores

Fix the final event and give every live label its final weight throughout
the prefix. Each deletion then contributes at least the weight removed
from the live sum. New scores are nonnegative, even on exceptional streams.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Menu.Lift

variable {d : ℕ} {E : Type*} [MeasurableSpace E]
    {ι : Type} [MeasurableSpace ι] {M : Model d} {π : Measure E}
    {z L : E → ℝ} {K : ι → Fin M.T → Kernel E E}
    (D : Lift M π z K) (C : Selector E ι)

private theorem deletion_lower (n : ℕ) {i k : ℕ} (hi : i + 1 ≤ k) :
    remainingWeight n k / population n ≤ eventWeight n (i+1) := by
  have hn : 0 < population n := by unfold population; positivity
  have hw : remainingWeight n k ≤ remainingWeight n (i+1) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (Nat.cast_le.mpr hi))
      (by positivity))
  have he : remainingWeight n i = Real.exp (1 / population n) * remainingWeight n (i+1) := by
    rw [remainingWeight,remainingWeight,← Real.exp_add,Nat.cast_succ,population]
    congr 1
    ring
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (1 / population n))
    (show 0 ≤ remainingWeight n (i+1) from (Real.exp_pos _).le)
  rw [← he,add_mul,one_mul,one_div,inv_mul_eq_div] at h
  rw [eventWeight,Nat.add_sub_cancel]
  exact (div_le_div_of_nonneg_right hw hn.le).trans (le_sub_iff_add_le.mpr h)

private theorem live_loss (h0 : ∀ y, 0 ≤ L y) (n : ℕ) (ζ : TargetNoise M E n) (i : ℕ) :
    D.targetLiveMean C n ζ i L ≤ D.targetLiveMean C n ζ (i+1) L +
      L (D.targetDeleted C n ζ (i+1)) / population n := by
  let X := D.targetLive C n ζ i
  let v := victimRank z X (ζ.2 i).1
  let b := D.targetEventBirth C i X (ζ.2 i)
  rw [targetLiveMean_eq_population,targetLiveMean_eq_population,← add_div]
  apply div_le_div_of_nonneg_right _ (by unfold population; positivity)
  change (∑ j, (L ∘ X) j) ≤ (∑ j, (L ∘ Function.update X v b) j) + L (X v)
  rw [Function.comp_update,Finset.sum_update_of_mem (Finset.mem_univ v),
    Finset.sdiff_singleton_eq_erase,← Finset.sum_erase_add Finset.univ (L ∘ X) (Finset.mem_univ v)]
  exact add_le_add (le_add_of_nonneg_left (h0 b)) le_rfl

theorem targetTotal_lower (h0 : ∀ y, 0 ≤ L y) (n : ℕ) (ζ : TargetNoise M E n) (k : ℕ) :
    remainingWeight n k * D.targetLiveMean C n ζ 0 L ≤ D.targetTotal C n ζ k L := by
  let w := remainingWeight n k
  have hw : 0 ≤ w := (Real.exp_pos _).le
  suffices h : ∀ i ≤ k, w * D.targetLiveMean C n ζ 0 L ≤
      D.targetDeadSum C n ζ i L + w * D.targetLiveMean C n ζ i L from h k le_rfl
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi
    refine (ih (Nat.le_of_succ_le hi)).trans ?_
    rw [targetDeadSum_succ,add_assoc]
    apply add_le_add le_rfl
    refine (mul_le_mul_of_nonneg_left (D.live_loss C h0 n ζ i) hw).trans ?_
    rw [mul_add,add_comm,← mul_div_assoc,← div_mul_eq_mul_div]
    exact add_le_add (mul_le_mul_of_nonneg_right (deletion_lower n hi) (h0 _)) le_rfl

theorem deadline_lower (h0 : ∀ y, 0 ≤ L y) (δ : ℝ) {A H : ℝ}
    (hA : 0 ≤ A) (hH : H ≤ A) (n : ℕ) (ζ : TargetNoise M E n) :
    r A * ((∑ j, L (ζ.1 j)) / population n) ≤
      D.targetTotal C n ζ (D.deadlineIndex C L δ H n ζ) L := by
  have hn : 0 < population n := by unfold population; positivity
  let k := D.deadlineIndex C L δ H n ζ
  have hk : k ≤ completed n A :=
    (D.deadlineIndex_le C ζ).trans (Nat.floor_mono (mul_le_mul_of_nonneg_left hH hn.le))
  have ht : (k : ℝ) / population n ≤ A :=
    (div_le_iff₀' hn).mpr ((Nat.cast_le.mpr hk).trans (Nat.floor_le (mul_nonneg hn.le hA)))
  have hw : r A ≤ remainingWeight n k := by
    rw [r,remainingWeight,neg_div]
    exact Real.exp_le_exp.mpr (neg_le_neg ht)
  exact (mul_le_mul_of_nonneg_right hw (div_nonneg
    (Finset.sum_nonneg fun j _ => h0 (ζ.1 j)) hn.le)).trans (D.targetTotal_lower C h0 n ζ k)

end ParticleReview.Menu.Lift
