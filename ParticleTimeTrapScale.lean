module

public import ParticleTimeTrapDefs

/-! # The delay scale and the gap between the two boxes

There are m opportunities for an inward jump after the first m
deletions. The holding probability is controlled by m / H, while
the lower bound for the delay is of order m / N.
-/

@[expose] public section
noncomputable section
open Filter Set Real NestedSampling Topology
namespace ParticleReview.Shrinking

def trapWait (s : ℝ) : ℕ := ⌊exp ((s-1/2)^4 - s)⌋₊

def trapTolerance (n : ℕ) : ℝ := exp (-3 * (trapWait (population n) : ℝ))

theorem trapTolerance_pos (n : ℕ) : 0 < trapTolerance n := exp_pos _

variable {s : ℝ}

theorem trapWait_upper (s : ℝ) :
    (trapWait s : ℝ) ≤ trapHeight s * exp (-s) := by
  rw [trapHeight,← exp_add,← sub_eq_add_neg]
  exact Nat.floor_le (exp_pos _).le

private theorem trap_exponents (hs : 17 ≤ s) :
    s^4/4 + 8 ≤ (s-1/2)^4 - 3*s ∧ (s-3/4)^4 + 8 ≤ (s-1/2)^4 - 3*s := by
  obtain ⟨a,ha,rfl⟩ := exists_nonneg_add_of_le hs
  constructor <;> rw [← sub_nonneg] <;> ring_nf <;> positivity

theorem trapWait_lower (hs : 17 ≤ s) :
    trapHeight s * exp (-2*s) ≤ (trapWait s : ℝ) := by
  have he : 1 ≤ exp ((s-1/2)^4 - 2*s) := one_le_exp_iff.mpr
    (by linarith only [hs,(trap_exponents hs).1,show 0 ≤ s^4 by positivity])
  have h := mul_le_mul_of_nonneg_left (show 2 ≤ exp s by linarith [add_one_le_exp s])
    (exp_pos ((s-1/2)^4 - 2*s)).le
  rw [← exp_add,show (s-1/2)^4-2*s+s = (s-1/2)^4-s by ring] at h
  rw [trapHeight, ← exp_add,show (s-1/2)^4 + -2*s = (s-1/2)^4-2*s by ring,trapWait]
  linarith only [he,h,Nat.lt_floor_add_one (exp ((s-1/2)^4 - s))]

theorem trapWait_pos (hs : 17 ≤ s) : 0 < trapWait s := by
  exact_mod_cast (mul_pos (trapHeight_pos _) (exp_pos _)).trans_le (trapWait_lower hs)

theorem trapWait_small (hs : 17 ≤ s) : (trapWait s : ℝ) ≤ exp (s^4) := by
  refine (trapWait_upper s).trans ?_
  rw [trapHeight,← exp_add,exp_le_exp]
  linarith [pow_le_pow_left₀ (by linarith : 0 ≤ s - 1/2)
    (show s - 1/2 ≤ s by linarith) 4]

private theorem trapWait_gap (hs : 17 ≤ s) (u : ℝ) (hu : u + 8 ≤ (s-1/2)^4 - 3*s) :
    8 * exp u ≤ (trapWait s : ℝ) / s := by
  have hp : 0 < s := by linarith
  rw [le_div_iff₀ hp]
  refine le_trans ?_ (trapWait_lower hs)
  refine (mul_le_mul (mul_le_mul_of_nonneg_right
    (show 8 ≤ exp 8 by linarith [add_one_le_exp 8]) (exp_pos u).le)
    (show s ≤ exp s by linarith [add_one_le_exp s]) hp.le (by positivity)).trans ?_
  rw [trapHeight,← exp_add,← exp_add,← exp_add,exp_le_exp]
  linarith only [hu]

theorem trapWait_large (hs : 17 ≤ s) :
    8 * exp (s^4/4) ≤ (trapWait s : ℝ) / s :=
  trapWait_gap hs _ (trap_exponents hs).1

theorem trapWait_inner (hs : 17 ≤ s) :
    8 * exp ((s-3/4)^4) ≤ (trapWait s : ℝ) / s :=
  trapWait_gap hs _ (trap_exponents hs).2

theorem trapWait_dominates (hs : 17 ≤ s) : s ≤ exp (s^4/4) := by
  apply le_trans _ (add_one_le_exp _)
  obtain ⟨a,ha,rfl⟩ := exists_nonneg_add_of_le hs
  rw [← sub_nonneg]; ring_nf; positivity

theorem trapWait_delay (hs : 17 ≤ s) {t : ℝ} (ht : t ≤ 3*(trapWait s : ℝ) + s) :
    exp (s^4/4) ≤ 3*(trapWait s : ℝ) + (trapWait s : ℝ) / s -
      2*exp ((s-3/4)^4) - log (2*s) - t := by
  have hp : 0 < s := by linarith
  linarith only [ht,trapWait_inner hs,trapWait_large hs,log_le_sub_one_of_pos (mul_pos two_pos hp),
    trapWait_dominates hs, hp]

theorem trap_population_atTop : Tendsto population atTop atTop :=
  tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop

theorem trapTolerance_submesh :
    Tendsto (fun n => population n * trapTolerance n) atTop (𝓝 0) := by
  have he := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp trap_population_atTop)
  refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg
    (show 0 ≤ population n by unfold population; positivity) (trapTolerance_pos n).le) ?_ he
  filter_upwards [trap_population_atTop.eventually_ge_atTop 17] with n hn
  have hp : 0 < population n := by linarith
  have hw : population n ≤ (trapWait (population n) : ℝ) := by
    have ha := (le_div_iff₀ hp).mp (trapWait_large hn)
    exact le_trans (le_mul_of_one_le_left hp.le (by linarith [trapWait_dominates hn])) ha
  refine le_trans (mul_le_mul_of_nonneg_right
    (show population n ≤ exp (population n) by linarith [add_one_le_exp (population n)])
    (trapTolerance_pos n).le) ?_
  change exp _ * exp _ ≤ exp (-population n)
  rw [← exp_add,exp_le_exp]
  linarith

end ParticleReview.Shrinking
