module

public import ParticlePoolScalar
public import ParticleMixKernel
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Algebra.Field.GeomSum

/-! # A continuous coin giving the finite-pool law

For m positive, the single-attempt hold probability is the m-th root
of the pool's seed coefficient. Factoring the difference of powers
avoids division by a possibly zero passing probability. -/

@[expose] public section
noncomputable section
open MeasureTheory Finset Set
namespace ParticleReview.Pool

variable {m : ℕ} {q : ℝ}

theorem hold_bounds (m : ℕ) (hq : q ∈ Icc (0:ℝ) 1) :
    (1-q)^m ≤ hold m q ∧ hold m q ≤ 1 := by
  have h0 := sub_nonneg.mpr hq.2
  have h1 := sub_le_self (1:ℝ) hq.1
  unfold hold
  rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor
  · have h := sum_le_sum (s := range (m+1)) (f := fun _ => (1-q)^m)
      (g := fun i => (1-q)^i) fun i hi =>
        pow_le_pow_of_le_one h0 h1 (Nat.le_of_lt_succ (mem_range.mp hi))
    simpa [mul_comm] using h
  · have h := sum_le_sum (s := range (m+1)) (f := fun i => (1-q)^i)
      (g := fun _ => (1:ℝ)) fun i _ => pow_le_one₀ h0 h1 (n := i)
    simpa using h

def clamp (a : ℝ) : Mix.Weight := projIcc 0 1 zero_le_one a

def root (m : ℕ) (a : ℝ) : ℝ := hold m (clamp a) ^ (m:ℝ)⁻¹

theorem root_nonneg (m : ℕ) (a : ℝ) : 0 ≤ root m a :=
  Real.rpow_nonneg ((pow_nonneg (sub_nonneg.mpr (clamp a).2.2) m).trans
    (hold_bounds m (clamp a).2).1) _

theorem root_pow (hm : 0 < m) (a : ℝ) : root m a ^ m = hold m (clamp a) :=
  Real.rpow_inv_natCast_pow ((pow_nonneg (sub_nonneg.mpr (clamp a).2.2) m).trans
    (hold_bounds m (clamp a).2).1) hm.ne'

def divisor (m : ℕ) (a : ℝ) : ℝ := ∑ i ∈ range m, root m a ^ i

theorem divisor_pos (hm : 0 < m) (a : ℝ) : 0 < divisor m a :=
  lt_of_lt_of_le (by simp : (0:ℝ) < root m a ^ (0:ℕ))
    (single_le_sum (f := fun i => root m a ^ i) (fun i _ => pow_nonneg (root_nonneg _ _) i)
      (mem_range.mpr hm))

def weight (m : ℕ) (a : ℝ) : Mix.Weight := clamp (rate m (clamp a) / divisor m a)

theorem continuous_weight (hm : 0 < m) : Continuous (weight m) := by
  have hc : Continuous (fun a => (clamp a).val) :=
    continuous_subtype_val.comp (continuous_projIcc (h := zero_le_one))
  have hr : Continuous (root m) := by
    unfold root hold
    exact Continuous.rpow_const (by fun_prop) (fun _ => Or.inr (by positivity))
  have hd : Continuous (divisor m) := by unfold divisor; fun_prop
  have ht : Continuous (fun a => rate m (clamp a)) := by unfold rate; fun_prop
  exact (continuous_projIcc (h := zero_le_one)).comp (ht.div hd fun a => (divisor_pos hm a).ne')

/-- The coin is computed once, at the empirical cut. The same probability
is used with independent noise in each of the m attempts. -/
theorem weight_pow (hm : 0 < m) (a : ℝ) :
    (1 - (weight m a).val * (clamp a).val)^m = hold m (clamp a) := by
  let q := (clamp a).val
  let c := rate m q / divisor m a
  have he : c * q = 1 - root m a := by
    unfold c
    rw [div_mul_eq_mul_div,div_eq_iff (divisor_pos hm a).ne']
    have hg := mul_geom_sum (root m a) m
    rw [root_pow hm] at hg
    change (root m a - 1) * divisor m a = hold m q - 1 at hg
    linarith [hold_add m q]
  rcases (clamp a).2.1.eq_or_lt with h | h
  · rw [← h,mul_zero,sub_zero,one_pow]
    simp [hold, div_self (show (m:ℝ)+1 ≠ 0 by positivity)]
  have hr : 1-q ≤ root m a ∧ root m a ≤ 1 := by
    rw [← pow_le_pow_iff_left₀ (sub_nonneg.mpr (clamp a).2.2) (root_nonneg m a) hm.ne',
      ← pow_le_pow_iff_left₀ (root_nonneg m a) zero_le_one hm.ne',one_pow,root_pow hm]
    exact hold_bounds m (clamp a).2
  have hc : c ∈ Icc (0:ℝ) 1 := by
    constructor
    · exact nonneg_of_mul_nonneg_left (he ▸ sub_nonneg.mpr hr.2) h
    · apply (mul_le_mul_iff_left₀ (show 0 < q from h)).mp
      rw [he,one_mul]
      linarith [hr.1]
  change (1 - (projIcc 0 1 zero_le_one c).val * q)^m = _
  rw [projIcc_of_mem _ hc]
  change (1 - c * q)^m = _
  rw [he,sub_sub_cancel,root_pow hm]

theorem weight_pow_of_mem (hm : 0 < m) (hq : q ∈ Icc (0:ℝ) 1) :
    (1 - (weight m q).val * q)^m = hold m q := by
  have he := weight_pow hm q
  rw [clamp,projIcc_of_mem _ hq] at he
  exact he

end ParticleReview.Pool
