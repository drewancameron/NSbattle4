module

public import ParticleTargetHit

/-! # Exact quadrature of a strict cut on the target row

A deletion contributes to a strict cut precisely after its first clearance.
The dead sum telescopes even on a miss. Only the live remainder then needs
a correction. The proof works for every target input stream. -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace NestedSampling.RankPresentation
variable {d : ℕ} {M : Model d} {S : RefreshSchedule M} {E : Type*}
  [MeasurableSpace E] (P : RankPresentation S E)

theorem victim_min {n : ℕ} (X : Label n → E) (o : OrderCode n) (i : Label n) :
    P.likelihood (X (P.victim X o)) ≤ P.likelihood (X i) := by
  classical
  let σ := decodeOrder n o
  let f := fun j => P.likelihood (X (σ j))
  let a := Finset.univ.inf' Finset.univ_nonempty f
  let ties := Finset.univ.filter (fun j => f j = a)
  have ht : ties.Nonempty := by
    obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, he.symm⟩⟩
  change f (ties.min' ht) ≤ P.likelihood (X i)
  rw [(Finset.mem_filter.mp (ties.min'_mem ht)).2]
  exact (Finset.inf'_le f (Finset.mem_univ (σ.symm i))).trans_eq (by simp [f])

theorem mass_targetDeleted_succ (n : ℕ) (ζ : TargetNoise M E n) (k : ℕ) :
    P.mass (P.targetDeleted n ζ (k+1)) = P.targetCurrentMass n ζ k := by
  let X := P.targetLive n ζ k
  let o := (ζ.2 k).1
  change P.mass (X (P.victim X o)) =
    Finset.univ.sup' Finset.univ_nonempty (fun i => P.mass (X i))
  refine le_antisymm (Finset.le_sup' (fun i => P.mass (X i)) (Finset.mem_univ _))
    (Finset.sup'_le _ _ fun i _ => ?_)
  exact measureReal_mono fun _ h => (P.victim_min X o i).trans h

/-- Each completed row acts linearly on signed marks. -/
def targetTotalLinear (H : ℝ) (n : ℕ) (ζ : TargetNoise M E n) : (E → ℝ) →ₗ[ℝ] ℝ where
  toFun g := P.targetTotalAt H g n ζ
  map_add' f g := by
    simp only [targetTotalAt, targetLiveMean, Pi.add_apply, mul_add, Finset.sum_add_distrib,
      add_div]
    ring
  map_smul' c f := by
    simp only [targetTotalAt, targetLiveMean, Pi.smul_apply, RingHom.id_apply, smul_eq_mul,
      mul_add, Finset.mul_sum, ← mul_div_assoc]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    · congr 1
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem targetTotalAt_const (H c : ℝ) (n : ℕ) (ζ : TargetNoise M E n) :
    P.targetTotalAt H (fun _ => c) n ζ = c := by
  have hN : (n:ℝ)+2 ≠ 0 := by positivity
  simp only [targetTotalAt, targetLiveMean, ← Finset.sum_mul, sum_eventWeight,
    Finset.sum_const, Finset.card_univ, Label, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_ofNat, population]
  field_simp
  ring

/-- Exact unit-cut formula including the terminal live correction on a miss. -/
theorem targetTotalAt_strict_cut_exact (H b : ℝ) (n : ℕ) (ζ : TargetNoise M E n) :
    let g := fun x => if P.mass x < r b then (1 : ℝ) else 0
    P.targetTotalAt H g n ζ = remainingWeight n (P.targetHit H b n ζ) -
      remainingWeight n (completed n H) * (1 - P.targetLiveMean n ζ (completed n H) g) := by
  intro g
  let k := completed n H
  let j := P.targetHit H b n ζ
  have hr : Finset.range j =
      (Finset.range k).filter (fun i => r b ≤ P.targetCurrentMass n ζ i) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    exact P.lt_targetHit_iff H b n ζ i
  have hw : (∑ i ∈ Finset.range k, eventWeight n (i+1) * g (P.targetDeleted n ζ (i+1))) =
      remainingWeight n j - remainingWeight n k := by
    calc
      _ = (∑ i ∈ Finset.range k, eventWeight n (i+1)) -
          (∑ i ∈ Finset.range j, eventWeight n (i+1)) := by
        rw [hr, Finset.sum_filter, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        dsimp only [g]
        rw [P.mass_targetDeleted_succ]
        by_cases h : r b ≤ P.targetCurrentMass n ζ i
        · simp [h, h.not_gt]
        · simp [h, not_le.mp h]
      _ = _ := by rw [sum_eventWeight, sum_eventWeight]; ring
  unfold targetTotalAt
  dsimp only
  rw [hw]
  dsimp only [k, j]
  ring

/-- The success may be at the cap itself. The clearing deletion still lies
outside, so the surviving weight uses the post-event index. -/
theorem targetTotalAt_strict_cut (H b : ℝ) (n : ℕ) (ζ : TargetNoise M E n)
    (hs : P.targetHitSuccess H b n ζ = true) :
    P.targetTotalAt H (fun x => if P.mass x < r b then 1 else 0) n ζ =
      remainingWeight n (P.targetHit H b n ζ) := by
  rw [targetHitSuccess, decide_eq_true_iff] at hs
  have hm (i : Label n) : P.mass (P.targetLive n ζ (completed n H) i) < r b :=
    lt_of_le_of_lt (Finset.le_sup' (fun j => P.mass (P.targetLive n ζ (completed n H) j))
      (Finset.mem_univ i)) hs
  have hN : (n:ℝ)+2 ≠ 0 := by positivity
  simp [P.targetTotalAt_strict_cut_exact H b n ζ, targetLiveMean, hm, Label, population, hN]

end NestedSampling.RankPresentation
