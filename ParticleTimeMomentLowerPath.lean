module

public import ParticleTimeMomentLowerSeed
public import ParticleLatePosteriorInverse

/-! # A pathwise lower bound for all completed totals

One initially high label controls early live remainders. After the
low labels have cleared, the remaining weights sum to the assigned
mass at clearance. Each carries at least the clearance likelihood.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

private theorem time_total_after (n : ℕ) (ω : Noise M.toSamplerData n) {j k : ℕ} (hjk : j ≤ k) :
    remainingWeight n j * M.likelihood (S.deleted n ω (j+1)) ≤
      gridTotal S M.likelihood n ω k := by
  let u := M.likelihood (S.deleted n ω (j+1))
  let W i := eventWeight n (i+1) * M.likelihood (S.deleted n ω (i+1))
  have hW : 0 ≤ ∑ i ∈ Finset.range j, W i :=
    Finset.sum_nonneg fun i _ => (mul_pos (eventWeight_succ_pos n i) (M.likelihood_pos _)).le
  have h : (remainingWeight n j - remainingWeight n k) * u ≤ ∑ i ∈ Finset.Ico j k, W i := by
    have he : (∑ i ∈ Finset.Ico j k, eventWeight n (i+1)) =
        remainingWeight n j - remainingWeight n k := by
      rw [Finset.sum_Ico_eq_sub _ hjk,sum_eventWeight,sum_eventWeight]
      ring
    rw [← he,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (eventWeight_succ_pos n i).le
    unfold u
    rw [← not_lt, M.likelihood_lt_iff_mass_lt,S.mass_deleted_succ,S.mass_deleted_succ]
    exact (S.antitone_currentMass n ω (Finset.mem_Ico.mp hi).1).not_gt
  rw [Finset.sum_Ico_eq_sub _ hjk] at h
  have hl : remainingWeight n k * u ≤ remainingWeight n k * S.liveMean n ω k M.likelihood :=
    mul_le_mul_of_nonneg_left (deleted_le_liveMean S n ω hjk) (exp_pos _).le
  change remainingWeight n j * u ≤ (∑ i ∈ Finset.range k, W i) + _
  linarith only [hW,h,hl]

theorem time_total_clear (n j : ℕ) (ω : Noise M.toSamplerData n) {z : ℝ}
    (hz : population n ≤ z) (hj : (j : ℝ) ≤ population n * z)
    (hi : ∃ i, exp (-z) < M.likelihood (ω.1 i))
    (hd : exp (-z) < M.likelihood (S.deleted n ω (j+1))) (k : ℕ) :
    -log (gridTotal S M.likelihood n ω k) < 3*z := by
  have hN : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hN' := zero_lt_one.trans_le hN
  have hw (i : ℕ) (h : i ≤ j) : exp (-z) ≤ remainingWeight n i := by
    rw [remainingWeight,neg_div]
    apply exp_le_exp.mpr
    exact neg_le_neg ((div_le_iff₀' hN').mpr ((Nat.cast_le.mpr h).trans hj))
  have h : exp (-z) * (exp (-z) / population n) ≤ gridTotal S M.likelihood n ω k := by
    rcases le_total k j with hk|hk
    · obtain ⟨i,hi⟩ := hi
      have hl : exp (-z) / population n ≤ S.liveMean n ω 0 M.likelihood := by
        apply div_le_div_of_nonneg_right _ hN'.le
        exact hi.le.trans (Finset.single_le_sum (f := fun i => M.likelihood (ω.1 i))
          (fun _ _ => (M.likelihood_pos _).le) (Finset.mem_univ i))
      refine (mul_le_mul (hw k hk) (hl.trans (liveMean_likelihood_mono S n ω (Nat.zero_le k)))
        (by positivity) (exp_pos _).le).trans (le_add_of_nonneg_left ?_)
      exact Finset.sum_nonneg fun i _ =>
        (mul_pos (eventWeight_succ_pos n i) (M.likelihood_pos _)).le
    · exact (mul_le_mul (hw j le_rfl) ((div_le_self (exp_pos _).le hN).trans hd.le)
        (by positivity) (exp_pos _).le).trans (time_total_after S n ω hk)
  have hh := Real.log_le_log (by positivity) h
  rw [log_mul (exp_pos _).ne' (by positivity),log_div (exp_pos _).ne' hN'.ne',log_exp] at hh
  linarith only [hz,hh,log_le_sub_one_of_pos hN']

end ParticleReview.Shrinking
