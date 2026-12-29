module

public import ParticleG3TotalBound
public import ParticleClockFit

/-! # Discounted variation of one founder's completed score

Retain the exact remaining weight on the positive variation. The
deletion part of the completed unit contribution is nondecreasing.
The estimate works on every stream, with all ties. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {g : Point d → ℝ} {B : ℝ}

private theorem discounted_step (bg : ∀ x, |g x| ≤ B) (n k : ℕ) (a : Label n)
    (ω : Noise M.toSamplerData n) :
    |totalScore S n (k+1) a ω g - totalScore S n k a ω g| ≤
      2*B * (2 * remainingWeight n (k+1) * familyIncrement S n k a ω -
        (familyTotal S n (k+1) a ω (fun _ => 1) - familyTotal S n k a ω (fun _ => 1))) := by
  have hg x : |g x - survivorMean S n k ω g| ≤ 2*B :=
    (abs_sub ..).trans ((add_le_add (bg x) (abs_survivorMean S bg n k ω)).trans_eq
      (two_mul _).symm)
  have hd := (unitWidth_gap n k).1
  have hv : 0 ≤ remainingWeight n (k+1) := (exp_pos _).le
  have hi := (familyIncrement_bounds S n k a ω).1
  have hl := familyLoss_nonneg S n k a ω
  have hw := (eventWeight_succ_pos n k).le
  rw [totalScore_succ_sub, familyTotal_one_succ_sub]
  apply (abs_sub ..).trans
  apply (add_le_add_left (abs_add_le ..) _).trans
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_sub_comm (population n * _),
    abs_of_nonneg hd, abs_of_nonneg hl, abs_of_nonneg hv, abs_of_nonneg hi, abs_of_nonneg hw]
  apply (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (hg _) (mul_nonneg hd hl))
    (mul_le_mul_of_nonneg_left (hg _) (mul_nonneg hv hi)))
    (mul_le_mul_of_nonneg_left (survivor_deviation_bound S bg n k a ω) hw)).trans_eq
  ring

private theorem unit_drop (n : ℕ) {j k : ℕ} (hjk : j ≤ k)
    (a : Label n) (ω : Noise M.toSamplerData n) :
    familyTotal S n j a ω (fun _ => 1) - familyTotal S n k a ω (fun _ => 1) ≤
      remainingWeight n j * familyRecordCount S n j a ω := by
  rw [familyTotal,familyTotal,familyLive_one,familyLive_one,add_sub_add_comm]
  refine add_le_of_nonpos_of_le (sub_nonpos.mpr ?_) ?_
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hjk)
      (fun i _ _ => mul_nonneg (mul_nonneg (mul_nonneg
        (by unfold population; positivity) (eventWeight_succ_pos n i).le)
        (familyLoss_nonneg S n i a ω)) zero_le_one)
  · exact (sub_le_self _ (mul_nonneg (exp_nonneg _) (familyLiveCount_nonneg S n k a ω))).trans
      (mul_le_mul_of_nonneg_left (familyLiveCount_le_record S n j a ω) (exp_nonneg _))

private theorem weight_anti (n : ℕ) : Antitone (remainingWeight n) := by
  intro j k hjk
  exact exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (Nat.cast_le.mpr hjk))
    (by positivity))

/-- Discounted variation between arbitrary completed indices. The founder
continues to count children after a successful move. -/
theorem totalScore_discount (bg : ∀ x, |g x| ≤ B) (n : ℕ) {j k : ℕ} (hjk : j ≤ k)
    (a : Label n) (ω : Noise M.toSamplerData n) :
    |totalScore S n k a ω g - totalScore S n j a ω g| ≤
      4*B * remainingWeight n j * familyRecordCount S n k a ω := by
  have hB := (abs_nonneg _).trans (bg 0)
  have hw : 0 ≤ remainingWeight n j := exp_nonneg _
  have hr : 0 ≤ familyRecordCount S n j a ω := zero_le_one.trans
    (familyRecordCount_bounds S n j a ω).1
  let U := fun i => familyTotal S n i a ω (fun _ => 1)
  let R := fun i => familyRecordCount S n i a ω
  have hh : |totalScore S n k a ω g - totalScore S n j a ω g| ≤
      2*B * (2 * remainingWeight n j * (R k - R j) + (U j - U k)) := by
    induction k, hjk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hw' := weight_anti n (hk.trans (Nat.le_succ k))
      have hinc := (familyIncrement_bounds S n k a ω).1
      refine (abs_sub_le _ (totalScore S n k a ω g) _).trans ?_
      apply (add_le_add (discounted_step S bg n k a ω) ih).trans
      unfold U R
      rw [familyRecordCount_succ]
      linear_combination 4 * B * familyIncrement S n k a ω * hw'
  have hd : U j - U k ≤ remainingWeight n j * R j := unit_drop S n hjk a ω
  apply hh.trans
  linear_combination 2 * B * hd + 2 * B * remainingWeight n j * hr

/-- A bound across one unit interval, uniform over both endpoints. -/
theorem totalScore_block (bg : ∀ x, |g x| ≤ B) (n l : ℕ) {j k : ℕ}
    (hj : completed n l ≤ j) (hjk : j ≤ k) (hk : k ≤ completed n ((l:ℝ)+1))
    (a : Label n) (ω : Noise M.toSamplerData n) :
    |totalScore S n k a ω g - totalScore S n j a ω g| ≤
      4*B * (exp (-(l:ℝ)) * familyRecordCount S n (completed n ((l:ℝ)+1)) a ω) := by
  have hB := (abs_nonneg _).trans (bg 0)
  have he : remainingWeight n (completed n l) = exp (-(l:ℝ)) := by
    rw [completed,show population n * l = (↑((n+2)*l : ℕ) : ℝ) by simp [population],
      Nat.floor_natCast,remainingWeight]
    push_cast
    rw [neg_div,mul_div_cancel_left₀ _ (by positivity : (n:ℝ) + 2 ≠ 0)]
  apply (totalScore_discount S bg n hjk a ω).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul ((weight_anti n hj).trans_eq he)
    (familyRecordCount_mono S n a ω hk)
    (zero_le_one.trans (familyRecordCount_bounds S n k a ω).1) (exp_nonneg _)) (by positivity)

end ParticleReview.Shrinking
