module

public import ParticleMixDeadline
import all ParticleIntrinsicLower
import Mathlib.Analysis.MeanInequalities

/-! # A common denominator bound for every event index

The initial cloud controls the first population of events. Thereafter
the exact widths on those first deletions suffice. Conservation of the
product of scores over labelled replacements gives a common geometric
lower bound without dividing by a possibly vanishing score.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Menu.Lift

private theorem prefix_amgm {α : Type*} {n : ℕ} (s : Finset α) (hs : s.card = n+2)
    (f : α → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ (1 / population n) ≤ (∑ i ∈ s, f i) / population n := by
  have hn : 0 < population n := by unfold population; positivity
  have hw : ∑ _i ∈ s, 1 / population n = 1 := by
    rw [Finset.sum_const,nsmul_eq_mul,hs,show ((n+2:ℕ):ℝ) = population n by simp [population]]
    exact mul_div_cancel₀ _ hn.ne'
  have h := Real.geom_mean_le_arith_mean_weighted s (fun _ => 1 / population n) f
    (fun _ _ => by positivity) hw hf
  rw [one_div]
  rwa [Real.finsetProd_rpow _ _ hf,← Finset.mul_sum,one_div,← div_eq_inv_mul] at h

variable {d : ℕ} {E : Type*} [MeasurableSpace E]
    {ι : Type} [MeasurableSpace ι] {M : Model d} {π : Measure E}
    {z L : E → ℝ} {K : ι → Fin M.T → Kernel E E}
    (D : Lift M π z K) (C : Selector E ι)

private theorem live_prod (n : ℕ) (ζ : TargetNoise M E n) (i : ℕ) :
    (∏ j, L (D.targetLive C n ζ i j)) * L (D.targetBirth C n ζ (i+1)) =
      L (D.targetDeleted C n ζ (i+1)) * ∏ j, L (D.targetLive C n ζ (i+1) j) := by
  let X := D.targetLive C n ζ i
  let v := victimRank z X (ζ.2 i).1
  let b := D.targetEventBirth C i X (ζ.2 i)
  change (∏ j, (L ∘ X) j) * L b = L (X v) * ∏ j, (L ∘ Function.update X v b) j
  rw [Function.comp_update,Finset.prod_update_of_mem (Finset.mem_univ v),
    Finset.sdiff_singleton_eq_erase,← Finset.prod_erase_mul Finset.univ (L ∘ X) (Finset.mem_univ v)]
  simp only [Function.comp_apply]
  ring

private theorem prefix_prod (n : ℕ) (ζ : TargetNoise M E n) (k : ℕ) :
    (∏ j, L (ζ.1 j)) * (∏ i ∈ Finset.range k, L (D.targetBirth C n ζ (i+1))) =
    (∏ i ∈ Finset.range k, L (D.targetDeleted C n ζ (i+1))) *
      (∏ j, L (D.targetLive C n ζ k j)) := by
  induction k with
  | zero => simp [targetLive]
  | succ k ih =>
    rw [Finset.prod_range_succ,Finset.prod_range_succ,← mul_assoc,ih,mul_assoc,
      D.live_prod C n ζ k,← mul_assoc]

private theorem prefix_dead (h0 : ∀ y, 0 ≤ L y) (n : ℕ) (ζ : TargetNoise M E n)
    {k : ℕ} (hk : n+2 ≤ k) :
    r 1 * ((∑ i ∈ Finset.range (n+2), L (D.targetDeleted C n ζ (i+1))) / population n) ≤
      D.targetTotal C n ζ k L := by
  have hn : 0 < population n := by unfold population; positivity
  have hw : remainingWeight n (n+2) = r 1 := by
    rw [remainingWeight,r,Nat.cast_add,Nat.cast_ofNat,neg_div,div_self (by positivity)]
  rw [targetTotal,← mul_div_assoc,← div_mul_eq_mul_div,Finset.mul_sum]
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg (Real.exp_pos _).le
    (div_nonneg (Finset.sum_nonneg fun _ _ => h0 _) hn.le))
  unfold targetDeadSum
  refine (Finset.sum_le_sum ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono hk) ?_)
  · intro i hi
    rw [← hw]
    exact mul_le_mul_of_nonneg_right (deletion_lower n (Finset.mem_range.mp hi)) (h0 _)
  intro i _ _
  exact mul_nonneg ((div_nonneg (Real.exp_pos _).le hn.le).trans
    (deletion_lower n (le_refl (i+1)))) (h0 _)

/-- Only the first N births and the N initial labels enter this bound,
even when the report index lies arbitrarily far beyond them. -/
theorem prefix_lower (h0 : ∀ y, 0 ≤ L y) (h1 : ∀ y, L y ≤ 1)
    (n : ℕ) (ζ : TargetNoise M E n) (k : ℕ) :
    r 1 * (((∏ j, L (ζ.1 j)) * ∏ i ∈ Finset.range (n+2), L (D.targetBirth C n ζ (i+1))) ^
      (1 / population n)) ≤ D.targetTotal C n ζ k L := by
  have hn : 0 < population n := by unfold population; positivity
  have hprod : 0 ≤ (∏ j, L (ζ.1 j)) *
      ∏ i ∈ Finset.range (n+2), L (D.targetBirth C n ζ (i+1)) :=
    mul_nonneg (Finset.prod_nonneg fun _ _ => h0 _) (Finset.prod_nonneg fun _ _ => h0 _)
  rcases le_total k (n+2) with hk | hk
  · have hw : r 1 ≤ remainingWeight n k := by
      rw [r,remainingWeight,neg_div]
      apply Real.exp_le_exp.mpr
      have ht : (k:ℝ) ≤ population n := by unfold population; exact_mod_cast hk
      exact neg_le_neg ((div_le_one hn).mpr ht)
    refine le_trans ?_ (D.targetTotal_lower C h0 n ζ k)
    refine mul_le_mul hw ?_ (Real.rpow_nonneg hprod _) (Real.exp_pos _).le
    refine le_trans ?_ (prefix_amgm (n := n) Finset.univ (by simp [Label])
      (fun j => L (ζ.1 j)) (fun _ _ => h0 _))
    exact Real.rpow_le_rpow hprod (mul_le_of_le_one_right
      (Finset.prod_nonneg fun _ _ => h0 _) (Finset.prod_le_one₀ (fun _ _ => h0 _)
        (fun _ _ => h1 _))) (by positivity)
  refine le_trans ?_ (D.prefix_dead C h0 n ζ hk)
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  refine le_trans ?_ (prefix_amgm (n := n) (Finset.range (n+2)) (by simp)
    (fun i => L (D.targetDeleted C n ζ (i+1))) (fun _ _ => h0 _))
  apply Real.rpow_le_rpow hprod _ (by positivity)
  rw [D.prefix_prod C n ζ (n+2)]
  exact mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ => h0 _)
    (Finset.prod_le_one₀ (fun _ _ => h0 _) (fun _ _ => h1 _))

end ParticleReview.Menu.Lift
