module

public import ParticleSectionGrid
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.Floor.Semifield

/-! # Nested dyadic rounding of section cuts

Both endpoints belong to every level. Integer division by two recovers
the preceding rounded index, including at the endpoint one. -/

@[expose] public section
noncomputable section
open NestedSampling Set
namespace ParticleReview.Growing

abbrev Dyadic (l : ℕ) := Fin (2^l+1)

def dyadicPoint {l : ℕ} (i : Dyadic l) : ℝ := i.val / (2:ℝ)^l

def toDyadic (l : ℕ) (x : ℝ) : Dyadic l :=
  ⟨min ⌊x * (2:ℝ)^l⌋₊ (2^l), Nat.lt_succ_of_le (min_le_right _ _)⟩

def dyadicParent {l : ℕ} (i : Dyadic (l+1)) : Dyadic l :=
  ⟨i.val / 2, by
    have h : i.val ≤ 2^l * 2 := (Nat.le_of_lt_succ i.isLt).trans_eq (pow_succ _ _)
    omega⟩

theorem leftEdge_mem_unit {n : ℕ} (i : SectionCell n) : leftEdge i ∈ Icc (0:ℝ) 1 := by
  unfold leftEdge population
  refine ⟨by positivity,(div_le_one (by positivity)).mpr ?_⟩
  exact_mod_cast Nat.le_of_lt_succ i.isLt

theorem dyadicPoint_mem_unit {l : ℕ} (i : Dyadic l) : dyadicPoint i ∈ Icc (0:ℝ) 1 := by
  unfold dyadicPoint
  refine ⟨by positivity,(div_le_one (by positivity)).mpr ?_⟩
  exact_mod_cast Nat.le_of_lt_succ i.isLt

theorem toDyadic_val {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (l : ℕ) :
    (toDyadic l x).val = ⌊x * (2:ℝ)^l⌋₊ := by
  refine min_eq_left (Nat.le_of_lt_succ ((Nat.floor_lt
    (mul_nonneg hx.1 (by positivity))).mpr ?_))
  push_cast
  exact (mul_le_of_le_one_left (by positivity) hx.2).trans_lt (lt_add_one _)

theorem parent_toDyadic {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (l : ℕ) :
    dyadicParent (toDyadic (l+1) x) = toDyadic l x := by
  apply Fin.ext
  change (toDyadic (l+1) x).val / 2 = (toDyadic l x).val
  rw [toDyadic_val hx,toDyadic_val hx,← Nat.floor_div_natCast,pow_succ,← mul_assoc]
  norm_num

theorem dyadic_dist {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (l : ℕ) :
    |x - dyadicPoint (toDyadic l x)| ≤ (1/2:ℝ)^l := by
  have h : 0 < (2:ℝ)^l := by positivity
  rw [dyadicPoint,toDyadic_val hx,abs_of_nonneg (sub_nonneg.mpr
    ((div_le_iff₀ h).mpr (Nat.floor_le (mul_nonneg hx.1 h.le)))),
    sub_le_iff_le_add,div_pow,one_pow,← add_div,le_div_iff₀ h,add_comm]
  exact (Nat.lt_floor_add_one _).le

theorem toDyadic_point {l : ℕ} (i : Dyadic l) : toDyadic l (dyadicPoint i) = i := by
  apply Fin.ext
  rw [toDyadic_val (dyadicPoint_mem_unit i),dyadicPoint,div_mul_cancel₀ _ (by positivity),
    Nat.floor_natCast]

theorem parent_dist {l : ℕ} (i : Dyadic (l+1)) :
    |dyadicPoint i - dyadicPoint (dyadicParent i)| ≤ (1/2:ℝ)^l := by
  have hx := dyadicPoint_mem_unit i
  simpa only [← parent_toDyadic hx l,toDyadic_point] using dyadic_dist hx l

/-- Least dyadic resolution with at least N² subintervals. -/
def dyadicDepth (n : ℕ) := Nat.clog 2 ((n+2)^2)

theorem dyadicDepth_cover (n : ℕ) : (n+2)^2 ≤ 2 ^ dyadicDepth n :=
  Nat.le_pow_clog (by decide) _

theorem dyadicDepth_le (n : ℕ) :
    (dyadicDepth n : ℝ) ≤ 4 * (1 + Real.log (population n)) := by
  have hN : 1 < (n+2)^2 := Nat.one_lt_pow (by decide) (by omega)
  have ht : 2 ^ (dyadicDepth n).pred < (n+2)^2 :=
    Nat.pow_pred_clog_lt_self (by decide) hN
  have hr : (2:ℝ) ^ (dyadicDepth n).pred ≤ population n ^ 2 := by
    unfold population
    exact_mod_cast ht.le
  have hl := Real.log_le_log (by positivity) hr
  rw [Real.log_pow,Real.log_pow] at hl
  have hh : 1/2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
    rw [Real.log_inv] at h
    linarith
  have hs : (dyadicDepth n : ℝ) ≤ ((dyadicDepth n).pred : ℝ) + 1 := by
    exact_mod_cast (show dyadicDepth n ≤ (dyadicDepth n).pred + 1 by rw [Nat.pred_eq_sub_one]; omega)
  rw [Nat.cast_ofNat] at hl
  linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) (dyadicDepth n).pred)]

end ParticleReview.Growing
