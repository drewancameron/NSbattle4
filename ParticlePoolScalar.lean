module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! # Coefficients for uniform selection from a strict pool

The coefficients multiply the seed value and the *unnormalised* integral
over passing candidates respectively. They remain defined when the cut
has zero mass. -/

@[expose] public section
noncomputable section
open MeasureTheory Finset
namespace ParticleReview.Pool

def mass {X : Type} [MeasurableSpace X] (μ : Measure X) (z : X → ℝ) (a : ℝ) :=
  ∫ y, if z y < a then (1:ℝ) else 0 ∂μ

def hold (m : ℕ) (q : ℝ) : ℝ :=
  (∑ i ∈ range (m+1), (1-q)^i) / ((m:ℝ)+1)

def rate (m : ℕ) (q : ℝ) : ℝ :=
  (∑ i ∈ range (m+1), ∑ j ∈ range i, (1-q)^j) / ((m:ℝ)+1)

@[simp] theorem hold_zero (q : ℝ) : hold 0 q = 1 := by simp [hold]
@[simp] theorem rate_zero (q : ℝ) : rate 0 q = 0 := by simp [rate]

theorem hold_succ (m : ℕ) (q : ℝ) :
    ((m:ℝ)+1+1)*hold (m+1) q = 1+((m:ℝ)+1)*(1-q)*hold m q := by
  unfold hold
  rw [Nat.cast_succ, mul_div_cancel₀ _ (by positivity), sum_range_succ', pow_zero]
  simp only [pow_succ', ← mul_sum]
  field_simp
  ring

theorem rate_succ (m : ℕ) (q : ℝ) :
    ((m:ℝ)+1+1)*rate (m+1) q = ((m:ℝ)+1)+((m:ℝ)+1)*(1-q)*rate m q := by
  have h (i : ℕ) : (∑ j ∈ range (i+1), (1-q)^j) = (1-q)*(∑ j ∈ range i, (1-q)^j) + 1 := by
    rw [sum_range_succ']
    simp only [pow_succ', ← mul_sum, pow_zero]
  unfold rate
  rw [Nat.cast_succ, mul_div_cancel₀ _ (by positivity), sum_range_succ']
  simp only [h,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,
    Nat.cast_succ,mul_one,range_zero,sum_empty,add_zero]
  field_simp
  ring

theorem hold_add (m : ℕ) (q : ℝ) : hold m q + q * rate m q = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    apply mul_left_cancel₀ (show (m:ℝ)+1+1 ≠ 0 by positivity)
    rw [mul_add,hold_succ,mul_left_comm _ q,rate_succ]
    linear_combination ((m:ℝ)+1)*(1-q)*ih

end ParticleReview.Pool
