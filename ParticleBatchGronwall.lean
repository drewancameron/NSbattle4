module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith

/-! # A discrete majorant for the batch record recursion

Each step adds a multiple of the preceding time's bound one level deeper
in the test hierarchy. A quadratic weight in depth costs at most a factor
four under this shift, uniformly over the time horizon. -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal NNReal
namespace ParticleReview.Batch
variable {Ω : Type*}

def majorant (a : ℝ) (Y : ℕ → Ω → ℝ) (k j : ℕ) : Ω → ℝ :=
  match j with
  | 0 => Y k
  | i+1 => majorant a Y k i + a • majorant a Y (k+1) i

theorem majorant_eq_sum (a : ℝ) (Y : ℕ → Ω → ℝ) (k j : ℕ) (ω : Ω) :
    majorant a Y k j ω = Y k ω + a * ∑ i ∈ Finset.range j, majorant a Y (k+1) i ω := by
  induction j with
  | zero => simp [majorant]
  | succ j ih =>
    rw [majorant,Pi.add_apply,Pi.smul_apply,smul_eq_mul,ih,Finset.sum_range_succ,mul_add,add_assoc]

variable {a : ℝ} {Y : ℕ → Ω → ℝ}

theorem majorant_nonneg (ha : 0 ≤ a) (hY : ∀ k ω, 0 ≤ Y k ω) (k j : ℕ) (ω : Ω) :
    0 ≤ majorant a Y k j ω := by
  induction j generalizing k with
  | zero => exact hY k ω
  | succ j ih => exact add_nonneg (ih k) (mul_nonneg ha (ih (k+1)))

theorem majorant_mono (ha : 0 ≤ a) (hY : ∀ k ω, 0 ≤ Y k ω) (k : ℕ) (ω : Ω) :
    Monotone (fun j => majorant a Y k j ω) :=
  monotone_nat_of_le_succ fun j =>
    le_add_of_nonneg_right (mul_nonneg ha (majorant_nonneg ha hY (k+1) j ω))

theorem majorant_lpNorm [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} {B : ℝ}
    (ha : 0 ≤ a) (hp : 1 ≤ p) (hB : 0 ≤ B)
    (hY : ∀ k, MemLp (Y k) p μ ∧ lpNorm (Y k) p μ ≤ B*((k:ℝ)+1)^2)
    (k j : ℕ) :
    MemLp (majorant a Y k j) p μ ∧
      lpNorm (majorant a Y k j) p μ ≤ B*((k:ℝ)+1)^2 * Real.exp (4*a*j) := by
  induction j generalizing k with
  | zero => simpa [majorant] using hY k
  | succ j ih =>
    rw [majorant]
    refine ⟨(ih k).1.add ((ih (k+1)).1.const_smul a), (lpNorm_add_le (ih k).1 hp).trans ?_⟩
    rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg ha]
    refine (add_le_add (ih k).2 (mul_le_mul_of_nonneg_left (ih (k+1)).2 ha)).trans ?_
    have hw : (((k+1:ℕ):ℝ)+1)^2 ≤ 4*((k:ℝ)+1)^2 := by
      rw [Nat.cast_succ]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have he := Real.exp_pos (4*a*j)
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hB) he.le) ha)).trans ?_
    rw [Nat.cast_succ,mul_add (4*a),mul_one,Real.exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (4*a)) he.le) (by positivity))
    exact le_of_eq (by ring)

end ParticleReview.Batch
