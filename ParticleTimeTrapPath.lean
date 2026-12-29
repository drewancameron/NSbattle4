module

public import ParticleLateStopBracket
public import StoppedPathDelta

/-! # Time cost of a delayed improvement

If the first m deletions have very small likelihood, later dead widths
carry at most the weight left after those deletions. A high live label
before the strict hit also gives a lower bound for the live mean there,
even if the label itself is later deleted. The bounds hold pathwise on
the original row with every tied survivor counted.
-/

@[expose] public section
noncomputable section
open Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {m n j : ℕ} {B : ℝ}

/-- Before deletion k+1, a uniform bound over live labels controls
the actual victim for every outcome of the fresh deletion order. -/
theorem time_trap_deleted_of_live (ω : Noise M.toSamplerData n)
    (hl : ∀ k < m, ∀ i, M.likelihood (live M.toSamplerData n ω k i) ≤ exp (-(m:ℝ))) :
    ∀ k < m, M.likelihood (deleted M.toSamplerData n ω (k+1)) ≤ exp (-(m:ℝ)) :=
  fun k hk => hl k hk (victim M.toSamplerData (live M.toSamplerData n ω k) (ω.2 k).1)

/-- Retain the geometric discount on every deletion following the low prefix. -/
theorem time_trap_dead (ω : Noise M.toSamplerData n) {k : ℕ} (hk : m ≤ k)
    (hl : ∀ i < m, M.likelihood (deleted M.toSamplerData n ω (i+1)) ≤ exp (-(m:ℝ))) :
    deadSum M.toSamplerData n ω k ≤ 2 * remainingWeight n m := by
  have hN : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hw : exp (-(m:ℝ)) ≤ remainingWeight n m := by
    rw [remainingWeight,neg_div]
    exact exp_le_exp.mpr (neg_le_neg (div_le_self (Nat.cast_nonneg _) hN))
  have hp : deadSum M.toSamplerData n ω m ≤ remainingWeight n m := by
    calc
      _ ≤ ∑ i ∈ Finset.range m, eventWeight n (i+1) * remainingWeight n m :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
          ((hl i (Finset.mem_range.mp hi)).trans hw) (eventWeight_succ_pos n i).le
      _ ≤ _ := by
        rw [← Finset.sum_mul,sum_eventWeight]
        exact mul_le_of_le_one_left (exp_pos _).le (sub_le_self _ (exp_pos _).le)
  have h : (∑ i ∈ Finset.Ico m k, eventWeight n (i+1) *
      M.likelihood (deleted M.toSamplerData n ω (i+1))) ≤
      ∑ i ∈ Finset.Ico m k, eventWeight n (i+1) :=
    Finset.sum_le_sum fun i _ => mul_le_of_le_one_right
      (eventWeight_succ_pos n i).le (M.likelihood_le_one _)
  rw [Finset.sum_Ico_eq_sub _ hk,Finset.sum_Ico_eq_sub _ hk,sum_eventWeight,sum_eventWeight] at h
  change deadSum M.toSamplerData n ω k - deadSum M.toSamplerData n ω m ≤ _ at h
  linarith only [h,hp,show 0 < remainingWeight n k from exp_pos _]

/-- This choice of tolerance keeps the strict test from ending the
run before the entire improvement window. -/
theorem time_trap_precedes_hit (ω : Noise M.toSamplerData n) (hm : 0 < m) :
    2*m < stopIndex M.toSamplerData n ω (exp (-3*(m:ℝ))) := by
  let K := stopIndex M.toSamplerData n ω (exp (-3*(m:ℝ)))
  have hv : remainingWeight n K ≤ exp (-3*(m:ℝ)) := by
    simpa only [index, PositivePayoff.likelihood_index, RefreshSchedule.gaussian_stopIndex]
      using weight_le (.gaussian M) (exp_pos (-3*(m:ℝ))) n ω
  have hN : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have h := (exp_le_exp.mp hv)
  rw [neg_div] at h
  unfold population at hN
  have hh : (↑(2*m) : ℝ) < (K:ℝ) := by
    push_cast
    linarith only [h, show 0 < (m:ℝ) from Nat.cast_pos.mpr hm,div_le_self (Nat.cast_nonneg K) hN]
  exact Nat.cast_lt.mp hh

theorem time_trap_delay (ω : Noise M.toSamplerData n) (hm : 0 < m) (hj : j ≤ 2*m)
    (hl : ∀ k < m, M.likelihood (deleted M.toSamplerData n ω (k+1)) ≤ exp (-(m:ℝ)))
    (hi : ∃ i, exp (-B) ≤ M.likelihood (live M.toSamplerData n ω j i)) :
    3*(m:ℝ) + m / population n - B - log (2 * population n) ≤
      firstHitTime M (exp (-3*(m:ℝ))) n ω := by
  let δ := exp (-3*(m:ℝ))
  let K := stopIndex M.toSamplerData n ω δ
  have hK : 2*m < K := time_trap_precedes_hit M ω hm
  have hN : 0 < population n := by unfold population; positivity
  have hδ : 0 < δ := exp_pos _
  have hmj : exp (-B) / population n ≤ liveMean M.toSamplerData n ω j M.likelihood := by
    obtain ⟨i,hi⟩ := hi
    apply div_le_div_of_nonneg_right _ hN.le
    exact hi.trans (Finset.single_le_sum
      (f := fun i => M.likelihood (live M.toSamplerData n ω j i))
      (fun _ _ => (M.likelihood_pos _).le) (Finset.mem_univ i))
  have hmk : exp (-B) / population n ≤ liveMean M.toSamplerData n ω K M.likelihood := by
    apply hmj.trans
    rw [← RefreshSchedule.gaussian_liveMean,← RefreshSchedule.gaussian_liveMean]
    exact liveMean_likelihood_mono (.gaussian M) n ω (hj.trans hK.le)
  have hh : remainingWeight n K * (exp (-B) / population n) <
      δ * (2 * remainingWeight n m) :=
    (mul_le_mul_of_nonneg_left hmk (exp_pos _).le).trans_lt
      ((stopIndex_spec _ n ω δ (stopExists_of_pos M n ω hδ)).2.trans_le
        (mul_le_mul_of_nonneg_left (time_trap_dead M ω (by omega : m ≤ K) hl) hδ.le))
  rw [← mul_div_assoc,div_lt_iff₀ hN,show δ * (2 * remainingWeight n m) * population n =
    δ * remainingWeight n m * (2 * population n) by ring] at hh
  have hlog := Real.log_le_log (mul_pos (exp_pos _) (exp_pos _)) hh.le
  unfold remainingWeight at hlog
  rw [log_mul (exp_pos _).ne' (exp_pos _).ne',log_mul (mul_pos hδ (exp_pos _)).ne'
    (by positivity),log_mul hδ.ne' (exp_pos _).ne'] at hlog
  unfold δ population at hlog
  simp only [log_exp,neg_div] at hlog
  change 3*(m:ℝ) + m / population n - B - log (2 * population n) ≤ K / population n
  unfold population
  linarith only [hlog]

theorem time_trap_delay_of_live (ω : Noise M.toSamplerData n) (hm : 0 < m) (hj : j ≤ 2*m)
    (hl : ∀ k < m, ∀ i, M.likelihood (live M.toSamplerData n ω k i) ≤ exp (-(m:ℝ)))
    (hi : ∃ i, exp (-B) ≤ M.likelihood (live M.toSamplerData n ω j i)) :
    3*(m:ℝ) + m / population n - B - log (2 * population n) ≤
      firstHitTime M (exp (-3*(m:ℝ))) n ω :=
  time_trap_delay M ω hm hj (time_trap_deleted_of_live M ω hl) hi

end ParticleReview.Shrinking
