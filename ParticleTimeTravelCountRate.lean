module

public import ParticleTimeTravelCount
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Count errors over the two halves of a travel epoch

The first estimate counts the cloud once. The second applies separately
to every possible midpoint label before taking their union. The cost of
that union is absorbed by the same log-squared exponential decay.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter Topology NestedSampling
namespace ParticleReview.Shrinking

/-- Number of births in one half of an epoch with T attempts per birth. -/
def timeTravelHalf (T n : ℕ) : ℕ := ⌈population n * (log (population n))^(T+2)⌉₊

private theorem travel_count_exponent (T n : ℕ) :
    (log (population n))^2 / 3 ≤
      (1 / log (population n))^T * timeTravelHalf T n / (3 * population n) := by
  have hN : 1 < population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp := zero_lt_one.trans hN
  have hl := log_pos hN
  have hB : population n * (log (population n))^(T+2) ≤ (timeTravelHalf T n:ℝ) := Nat.le_ceil _
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ (1 / log (population n))^T)) (by positivity))
  rw [pow_add,div_pow,one_pow]
  field_simp

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  {F : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → ℕ} {A : ℕ → Set Ω} {n T : ℕ}

/-- Errors before the midpoint with every alternative outcome excluded. -/
theorem time_travel_count_first (h : TravelCount P F X A (n+2) (timeTravelHalf T n)
    ((1 / log (population n))^T)) :
    P.real (A (timeTravelHalf T n)) ≤
      population n * exp (-(log (population n))^2 / 3) * P.real (A 0) := by
  have ht := time_travel_count P h
  rw [show ((n+2:ℕ):ℝ) = population n by simp [population]] at ht
  refine ht.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by unfold population; positivity)) measureReal_nonneg)
  rw [neg_div]
  exact neg_le_neg (travel_count_exponent T n)

/-- Errors for one specified family in the second half. A count that
ends on extinction does not contribute to the error. -/
theorem time_travel_count_second (h : TravelCount P F X A (n+2) (timeTravelHalf T n)
    ((1 / log (population n))^T / 2)) :
    P.real (A (timeTravelHalf T n)) ≤
      population n * exp (-(log (population n))^2 / 6) * P.real (A 0) := by
  have ht := time_travel_count P h
  rw [show ((n+2:ℕ):ℝ) = population n by simp [population]] at ht
  refine ht.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by unfold population; positivity)) measureReal_nonneg)
  rw [div_mul_eq_mul_div,div_right_comm]
  linarith only [travel_count_exponent T n]

/-- The midpoint family may be selected after seeing the final cloud.
The same estimate holds on any common set U of starting histories. -/
theorem time_travel_count_families {Y : Label n → ℕ → Ω → ℕ} {D : Label n → ℕ → Set Ω}
    {U : Set Ω} (hU : ∀ i, D i 0 ⊆ U)
    (h : ∀ i, TravelCount P F (Y i) (D i) (n+2) (timeTravelHalf T n)
      ((1 / log (population n))^T / 2)) :
    P.real (⋃ i, D i (timeTravelHalf T n)) ≤
      (population n)^2 * exp (-(log (population n))^2 / 6) * P.real U := by
  have hN : 0 < population n := by unfold population; positivity
  refine (measureReal_iUnion_fintype_le _).trans ?_
  refine (Finset.sum_le_sum fun i _ => (time_travel_count_second P (h i)).trans
    (mul_le_mul_of_nonneg_left (measureReal_mono (hU i)) (by positivity))).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  simp only [Label,Fintype.card_fin,show ((n+2:ℕ):ℝ) = population n by simp [population]]
  ring

/-- Both error estimates beat every fixed polynomial prefactor. -/
theorem time_travel_count_rate (p : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n => (population n)^p * exp (-(log (population n))^2 / c))
      atTop (𝓝 0) := by
  have ht : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hl := tendsto_log_atTop.comp ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hl))
    (Eventually.of_forall fun n => by unfold population; positivity) ?_
  filter_upwards [hl.eventually_ge_atTop (c*(p+1:ℝ))] with n hn
  have hN : 0 < population n := by unfold population; positivity
  change c*(p+1:ℝ) ≤ log (population n) at hn
  change _ ≤ exp (-log (population n))
  rw [show population n ^ p = exp (p * log (population n)) by
    rw [exp_nat_mul,exp_log hN],← exp_add,exp_le_exp,neg_div,← sub_eq_add_neg,
    sub_le_iff_le_add',← sub_le_iff_le_add,le_div_iff₀ hc]
  linarith only [mul_le_mul_of_nonneg_left hn (le_trans (by positivity) hn)]

end ParticleReview.Shrinking
