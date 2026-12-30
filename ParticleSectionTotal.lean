module

public import ParticleSectionMaxRecord
public import ParticleSectionFluid

/-! # Completed totals from record and live-mean errors

Subtract the current record error times remaining volume divided by N.
In the resulting process each local error is controlled by the exact
event weight, so the accumulated bound is independent of the horizon.
-/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
namespace ParticleReview.Growing
open Pool Menu

variable {X Ω : Type} {n : ℕ}

private theorem pop_pos (n : ℕ) : 0 < population n := by unfold population; positivity

private theorem remain_pos (n k : ℕ) : 0 < remainingWeight n k := Real.exp_pos _

/-- The post-removal volume divided by N underestimates the exact
width by at most a 1/N fraction of that width. -/
theorem eventWeight_correction (n k : ℕ) :
    eventWeight n (k+1) - remainingWeight n (k+1) / population n ∈
      Set.Icc (0:ℝ) (eventWeight n (k+1) / population n) := by
  have hn := pop_pos n
  have hp := remain_pos n (k+1)
  have hq := remain_pos n k
  have he : remainingWeight n k = Real.exp (1 / population n) * remainingWeight n (k+1) := by
    rw [remainingWeight, remainingWeight, ← Real.exp_add, Nat.cast_succ, population]
    congr 1
    ring
  have he' : remainingWeight n (k+1) = Real.exp (-(1 / population n)) * remainingWeight n k := by
    rw [he, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rw [eventWeight, Nat.add_sub_cancel]
  constructor
  · have hl := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (1 / population n)) hp.le
    rw [← he, add_mul, one_mul, one_div, inv_mul_eq_div] at hl
    linarith
  · have hu := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(1 / population n))) hq.le
    rw [← he', add_mul, one_mul, neg_mul, one_div, inv_mul_eq_div] at hu
    rw [sub_div]
    linarith

private theorem live_bound {f : X → ℝ} (hb : ∀ x, |f x| ≤ 1) (k : ℕ)
    (ξ : Location.History X n) : |Location.History.liveMean f n k ξ| ≤ 1 := by
  have hn : 0 < (n : ℝ) + 2 := by positivity
  rw [Location.History.liveMean, abs_div, abs_of_pos hn, div_le_iff₀ hn]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun i _ => hb _).trans_eq ?_)
  simp [Label]

private theorem record_increment (z f : X → ℝ) (F : ℝ → X → Ω → X)
    (ζ : DirectNoise X Ω n) (k : ℕ) :
    let ξ := directHistory z F n ζ
    recordSum z f (Slice.past z F (k+1) ζ) - recordSum z f (Slice.past z F k ζ) =
      population n * (Location.History.liveMean f n (k+1) ξ - Location.History.liveMean f n k ξ) +
        f ((ξ k).1 (victimRank z (ξ k).1 (ξ k).2.1)) := by
  let ξ := directHistory z F n ζ
  let d (i : ℕ) := f ((ξ i).1 (victimRank z (ξ i).1 (ξ i).2.1))
  let S (k : ℕ) := ∑ i, f ((ξ k).1 i)
  change S (k+1) + (∑ i : Fin (k+1), d i) - (S k + ∑ i : Fin k, d i) =
    population n * (S (k+1) / population n - S k / population n) + d k
  rw [Fin.sum_univ_castSucc (fun i : Fin (k+1) => d i), mul_sub,
    mul_div_cancel₀ _ (pop_pos n).ne', mul_div_cancel₀ _ (pop_pos n).ne']
  simp only [Fin.val_castSucc, Fin.val_last]
  ring

variable [MeasurableSpace X]

private def adjusted (π : Measure X) (z f : X → ℝ) (F : ℝ → X → Ω → X)
    (ζ : DirectNoise X Ω n) (k : ℕ) :=
  Location.History.total z f n k (directHistory z F n ζ) - (∫ x, f x ∂π) -
    remainingWeight n k / population n *
      (recordSum z f (Slice.past z F k ζ) - fluid π z n k f)

private theorem adjusted_zero (π : Measure X) (z f : X → ℝ) (F : ℝ → X → Ω → X)
    (ζ : DirectNoise X Ω n) : adjusted π z f F ζ 0 = 0 := by
  have hn := pop_pos n
  simp only [adjusted, Location.History.total, Location.History.deadSum,
    Location.History.liveMean, Finset.range_zero, Finset.sum_empty, remainingWeight,
    Nat.cast_zero, neg_zero, zero_div, Real.exp_zero, recordSum, Slice.past, fluid,
    Finset.univ_eq_empty]
  unfold population at *
  field_simp
  ring

private theorem adjusted_step (π : Measure X) (z f : X → ℝ) (F : ℝ → X → Ω → X)
    (ζ : DirectNoise X Ω n) (k : ℕ) :
    let ξ := directHistory z F n ζ
    let m := Location.History.liveMean f n k ξ
    let d := f ((ξ k).1 (victimRank z (ξ k).1 (ξ k).2.1))
    let w := remainingWeight n (k+1) / population n
    adjusted π z f F ζ (k+1) - adjusted π z f F ζ k =
      eventWeight n (k+1) / population n *
        (recordSum z f (Slice.past z F k ζ) - fluid π z n k f) +
      w * (inflow π z n k f - m) + (eventWeight n (k+1) - w) * (d - m) := by
  have hn := pop_pos n
  have hr := record_increment z f F ζ k
  dsimp only at hr ⊢
  rw [adjusted, adjusted, Location.History.total, Location.History.total,
    Location.History.deadSum, Location.History.deadSum, Finset.sum_range_succ,
    fluid_succ, sub_eq_iff_eq_add.mp hr, eventWeight, Nat.add_sub_cancel]
  field_simp
  ring

/-- Deterministic transfer to completed totals with the original exact
weights. No restriction on the horizon or the birth mechanism is needed. -/
theorem total_le_of_record (z f : X → ℝ) (F : ℝ → X → Ω → X)
    (ζ : DirectNoise X Ω n) (j : ℕ) {π : Measure X} {R L : ℝ}
    (hb : ∀ x, |f x| ≤ 1) (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hr : ∀ i ≤ j, |recordSum z f (Slice.past z F i ζ) - fluid π z n i f| ≤ R)
    (hl : ∀ i ≤ j, |Location.History.liveMean f n i (directHistory z F n ζ) -
      inflow π z n i f| ≤ L) :
    |Location.History.total z f n j (directHistory z F n ζ) - ∫ x, f x ∂π| ≤
      2 * (R / population n + L + 1 / population n) := by
  let C := 2 * (R / population n + L + 1 / population n)
  let ξ := directHistory z F n ζ
  let Y := adjusted π z f F ζ
  have hn := pop_pos n
  have hC : R / population n + L + 2 / population n ≤ C := by
    unfold C
    rw [show 2 / population n = 2 * (1 / population n) by ring]
    linarith [div_nonneg hR hn.le]
  have hstep (k : ℕ) (hk : k ≤ j) : |Y (k+1) - Y k| ≤ eventWeight n (k+1) * C := by
    let w := remainingWeight n (k+1) / population n
    let e := eventWeight n (k+1)
    let m := Location.History.liveMean f n k ξ
    let d := f ((ξ k).1 (victimRank z (ξ k).1 (ξ k).2.1))
    have hd : |d - m| ≤ 2 := (abs_sub _ _).trans
      ((add_le_add (hb _) (live_bound hb k ξ)).trans_eq (by norm_num))
    have hm : |inflow π z n k f - m| ≤ L := (abs_sub_comm _ _).trans_le (hl k hk)
    have he : 0 < e := eventWeight_succ_pos n k
    have hw : 0 < w := div_pos (remain_pos n _) hn
    have hcorr : e - w ∈ Set.Icc (0:ℝ) (e / population n) := eventWeight_correction n k
    unfold Y
    rw [adjusted_step]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (div_pos he hn), abs_of_pos hw,
      abs_of_nonneg hcorr.1]
    refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hr k hk) (div_pos he hn).le)
      (mul_le_mul (sub_nonneg.mp hcorr.1) hm (abs_nonneg _) he.le))
      (mul_le_mul hcorr.2 hd (abs_nonneg _) (div_pos he hn).le)).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hC he.le)
    ring
  have hy : |Y j| ≤ (1 - remainingWeight n j) * C := by
    have he := Finset.sum_range_sub Y j
    rw [show Y 0 = 0 from adjusted_zero π z f F ζ, sub_zero] at he
    rw [← he, ← sum_eventWeight, Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i hi =>
      hstep i (Finset.mem_range.mp hi).le)
  have hc : R / population n ≤ C := by linarith [div_pos (show (0:ℝ) < 2 by norm_num) hn]
  have hw := remain_pos n j
  have hterm : |remainingWeight n j / population n *
      (recordSum z f (Slice.past z F j ζ) - fluid π z n j f)| ≤ remainingWeight n j * C := by
    rw [abs_mul, abs_of_pos (div_pos hw hn), div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right (hr j le_rfl) hn.le).trans hc) hw.le
  unfold Y adjusted at hy
  have hsum := (abs_add_le _ _).trans (add_le_add hy hterm)
  rw [sub_add_cancel] at hsum
  exact hsum.trans_eq (by change _ = C; ring)

end ParticleReview.Growing
