module

public import ParticleG3Total
public import ParticleG3Slot

/-! # G3. Exact control of the observed total scores

In each family only births can increase the completed unit contribution.
Bounding its positive variation and retaining its signed net change controls
both the score over an arbitrary run and the spatial sum of one-step changes.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
  {g : Point d → ℝ} {C H : ℝ}

theorem survivorMean_eq (n k : ℕ) (ω : Noise M.toSamplerData n) (f : Point d → ℝ) :
    survivorMean S n k ω f =
      (population n * S.liveMean n ω k f - f (S.deleted n ω (k+1))) / (n+1:ℝ) := by
  rw [survivorMean, RefreshSchedule.liveMean, population,
    mul_div_cancel₀ _ (by positivity : (n:ℝ)+2 ≠ 0),
    Fin.sum_univ_succAbove (fun i => f (S.live n ω k i)) (victimLabel S n k ω)]
  change _ = (f (S.deleted n ω (k+1)) + _ - f (S.deleted n ω (k+1))) / _
  rw [add_sub_cancel_left]

theorem measurable_survivorMean (n k : ℕ) (hg : Measurable g) :
    Measurable[deletionSigma M.toSamplerData n k] (fun ω => survivorMean S n k ω g) := by
  simp_rw [survivorMean_eq, RefreshSchedule.liveMean]
  exact ((((Finset.measurable_fun_sum _ fun i _ => hg.comp
    ((measurable_pi_apply i).comp (S.measurable_live_deletionHistory n k))).div_const _).const_mul
    _).sub (hg.comp (S.measurable_deleted_deletionHistory n k))).div_const _

theorem measurable_familyLoss (n k : ℕ) (a : Label n) :
    Measurable[deletionSigma M.toSamplerData n k] (familyLoss S n k a) :=
  (measurable_of_countable (fun p : (Label n → Label n) × Label n =>
    if p.1 p.2 = a then (1:ℝ) else 0)).comp
    (((measurable_family S n k).mono (completed_le_deletionSigma M.toSamplerData n k)
      le_rfl).prodMk (measurable_victimLabel S n k))

theorem measurable_familyTotal (n k : ℕ) (a : Label n) (hg : Measurable g) :
    Measurable[completedFiltration M.toSamplerData n k] (fun ω => familyTotal S n k a ω g) := by
  have hd (j : ℕ) (hj : j ∈ Finset.range k) :=
    (deletionSigma_le_completed_succ M.toSamplerData n j).trans
      ((completedFiltration M.toSamplerData n).mono (Finset.mem_range.mp hj))
  have hm : Measurable[completedFiltration M.toSamplerData n k]
      (fun ω => familyLive S n k a ω g) := by
    have he (ω) : familyLive S n k a ω g = familyRecord S n k a ω g -
        ∑ j ∈ Finset.range k, familyLoss S n j a ω * g (S.deleted n ω (j+1)) := by
      simp only [familyRecord_eq_live_add_deleted, familyLoss, add_sub_cancel_right]
    simp_rw [he]
    exact (measurable_familyRecord S n k a hg).sub (Finset.measurable_fun_sum _ fun j hj =>
      ((measurable_familyLoss S n j a).mul (hg.comp
        (S.measurable_deleted_deletionHistory n j))).mono (hd j hj) le_rfl)
  refine Measurable.add (Finset.measurable_fun_sum _ fun j hj => ?_) (hm.const_mul _)
  exact (((measurable_familyLoss S n j a).const_mul _).mul (hg.comp
    (S.measurable_deleted_deletionHistory n j))).mono (hd j hj) le_rfl

theorem measurable_totalScore (n k : ℕ) (a : Label n) (hg : Measurable g) :
    Measurable[completedFiltration M.toSamplerData n k] (fun ω => totalScore S n k a ω g) := by
  have hi : Measurable[completedFiltration M.toSamplerData n k] (fun ω => S.liveMean n ω 0 g) := by
    have hm : Measurable[completedFiltration M.toSamplerData n k]
        (completedHistory M.toSamplerData n k) := comap_measurable _
    exact (Finset.measurable_fun_sum _ fun i _ => hg.comp
      ((measurable_pi_apply i).comp hm.fst)).div_const _
  refine ((measurable_familyTotal S n k a hg).sub hi).sub (Finset.measurable_fun_sum _ fun j hj => ?_)
  have hle := (completedFiltration M.toSamplerData n).mono (Finset.mem_range.mp hj)
  exact ((measurable_survivorMean S n j hg).mono
    ((deletionSigma_le_completed_succ M.toSamplerData n j).trans hle) le_rfl).mul
      (((measurable_familyTotal S n (j+1) a measurable_const).mono hle le_rfl).sub
        ((measurable_familyTotal S n j a measurable_const).mono
          ((completedFiltration M.toSamplerData n).mono (Finset.mem_range.mp hj).le) le_rfl))

theorem abs_survivorMean (bg : ∀ x, |g x| ≤ C) (n k : ℕ) (ω : Noise M.toSamplerData n) :
    |survivorMean S n k ω g| ≤ C := by
  rw [survivorMean, abs_div, abs_of_pos (by positivity : 0 < (n+1:ℝ)), div_le_iff₀ (by positivity)]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  exact (Finset.sum_le_sum (fun _ _ => bg _)).trans_eq (by simp [mul_comm])

theorem familyLoss_nonneg (n k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) :
    0 ≤ familyLoss S n k a ω := by unfold familyLoss; split <;> norm_num

theorem unitWidth_gap (n k : ℕ) :
    remainingWeight n k - population n * eventWeight n (k+1) ∈ Icc (0:ℝ) (1 / population n) := by
  have hN : 0 < population n := by unfold population; positivity
  have he : remainingWeight n (k+1) = remainingWeight n k * Real.exp (-(1/population n)) := by
    rw [remainingWeight, remainingWeight, ← Real.exp_add]
    push_cast
    congr 1
    unfold population
    ring
  have hd : population n * eventWeight n (k+1) ≤ remainingWeight n k := by
    rw [mul_comm, ← le_div_iff₀ hN]
    simp only [eventWeight, Nat.add_sub_cancel, he, ← mul_one_sub, div_eq_mul_one_div
      (remainingWeight n k) (population n)]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.one_sub_le_exp_neg (1/population n)])
      (Real.exp_pos _).le
  have hl : remainingWeight n (k+1) ≤ population n * eventWeight n (k+1) := by
    rw [mul_comm, ← div_le_iff₀ hN, eventWeight_eq_g5 n (k+1) (by omega)]
    exact le_mul_of_one_le_left (div_nonneg (Real.exp_pos _).le hN.le)
      (widthFactor_relative_bounds n).1
  refine ⟨sub_nonneg.mpr hd, (sub_le_sub_left hl _).trans ?_⟩
  change eventWeight n (k+1) ≤ _
  rw [le_div_iff₀ hN, mul_comm]
  exact hd.trans (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)))

theorem survivor_deviation_bound (bg : ∀ x, |g x| ≤ C) (n k : ℕ) (a : Label n)
    (ω : Noise M.toSamplerData n) :
    |familySurvivor S n k a ω g - survivorMean S n k ω g * familySurvivorCount S n k a ω| ≤
      2*C * familySurvivorCount S n k a ω := by
  have hs : 0 ≤ familySurvivorCount S n k a ω :=
    Finset.sum_nonneg fun _ _ => by split <;> norm_num
  apply (abs_sub ..).trans
  rw [abs_mul, abs_of_nonneg hs, two_mul, add_mul]
  exact add_le_add (familySurvivor_bound S n k a ω bg)
    (mul_le_mul_of_nonneg_right (abs_survivorMean S bg n k ω) hs)

theorem totalScore_step_bound (bg : ∀ x, |g x| ≤ C) (n k : ℕ) (a : Label n)
    (ω : Noise M.toSamplerData n) :
    |totalScore S n (k+1) a ω g - totalScore S n k a ω g| ≤
      2*C * (2 * familyIncrement S n k a ω -
        (familyTotal S n (k+1) a ω (fun _ => 1) - familyTotal S n k a ω (fun _ => 1))) := by
  have hC := (abs_nonneg _).trans (bg 0)
  have hg x : |g x - survivorMean S n k ω g| ≤ 2*C :=
    (abs_sub ..).trans ((add_le_add (bg x) (abs_survivorMean S bg n k ω)).trans_eq
      (two_mul _).symm)
  have hd := (unitWidth_gap n k).1
  have hv : 0 ≤ remainingWeight n (k+1) := (Real.exp_pos _).le
  have hv1 : remainingWeight n (k+1) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity))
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
    (mul_le_mul_of_nonneg_left (survivor_deviation_bound S bg n k a ω) hw)).trans
  linear_combination 4*C * (mul_le_of_le_one_left hi hv1)

theorem totalScore_bound (bg : ∀ x, |g x| ≤ C) (n k : ℕ) (a : Label n)
    (ω : Noise M.toSamplerData n) :
    |totalScore S n k a ω g| ≤ 4*C * familyRecordCount S n k a ω := by
  have hC := (abs_nonneg _).trans (bg 0)
  have h : |totalScore S n k a ω g| + 2*C * familyTotal S n k a ω (fun _ => 1) ≤
      4*C * familyRecordCount S n k a ω := by
    induction k with
    | zero =>
      simp only [totalScore_zero, familyTotal_zero, familyRecordCount,
        Finset.range_zero, Finset.sum_empty]
      linarith [(abs_sub ..).trans (add_le_add (bg (ω.1 a)) (abs_liveMean S bg n ω 0))]
    | succ k ih =>
      rw [familyRecordCount_succ]
      have hu := (abs_sub_abs_le_abs_sub (totalScore S n (k+1) a ω g)
        (totalScore S n k a ω g)).trans (totalScore_step_bound S bg n k a ω)
      linear_combination ih + hu
  have hA : 0 ≤ familyTotal S n k a ω (fun _ => 1) := by
    rw [familyTotal, familyLive_one]
    exact add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg
      (mul_nonneg (by unfold population; positivity) (eventWeight_succ_pos n j).le)
        (familyLoss_nonneg S n j a ω)) zero_le_one)
      (mul_nonneg (Real.exp_pos _).le (familyLiveCount_nonneg S n k a ω))
  exact (le_add_of_nonneg_right (mul_nonneg (by positivity) hA)).trans h

theorem totalScore_l1 (bg : ∀ x, |g x| ≤ C) (n k : ℕ) (ω : Noise M.toSamplerData n) :
    (∑ a, |totalScore S n (k+1) a ω g - totalScore S n k a ω g|) ≤ 4*C := by
  apply (Finset.sum_le_sum fun a _ => totalScore_step_bound S bg n k a ω).trans_eq
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    sum_familyTotal_one, sum_familyTotal_one]
  simp [familyIncrement]
  ring

theorem g3Observed_total (_hH : 0 ≤ H) (hg : Measurable g) (bg : ∀ x, |g x| ≤ C) :
    ∃ B, G3Observed S H (fun n k a ω => totalScore S n k a ω g) B := by
  have hC := (abs_nonneg _).trans (bg 0)
  refine ⟨4*C, by positivity, fun n k _ a => (measurable_totalScore S n k a hg).mono
    ((completedFiltration M.toSamplerData n).le _) le_rfl,
    fun n k _ a ω => totalScore_bound S bg n k a ω, fun n k _ ω => ?_⟩
  exact (totalScore_l1 S bg n k ω).trans (by linarith)

end ParticleReview
