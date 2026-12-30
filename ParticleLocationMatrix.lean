module

public import ParticleHardDensity

/-! # A uniformly invertible matrix on the full parameter cube

The matrix takes a physical displacement back to the noise coordinates.
Its determinant is the density multiplier for a normalized location
proposal. The bounds cover all grid points as well as all fitted shapes. -/

@[expose] public section
noncomputable section
namespace ParticleReview.Location
open Gate

def a (p : Shape) : ℝ := 1 + (p 0 : ℝ)
def b (p : Shape) : ℝ := 1 + (p 1 : ℝ)
def c (p : Shape) : ℝ := (p 2 : ℝ) - 1/2
def det (p : Shape) : ℝ := a p * b p - c p ^ 2
def mul (p : Shape) (x : ℝ × ℝ) : ℝ × ℝ :=
  (a p * x.1 + c p * x.2, c p * x.1 + b p * x.2)
def level (p : Shape) (x : ℝ × ℝ) : ℝ := (mul p x).1 ^ 2 + (mul p x).2 ^ 2

theorem a_bounds (p : Shape) : 1 ≤ a p ∧ a p ≤ 2 := by
  unfold a
  constructor <;> linarith only [(p 0).2.1,(p 0).2.2]

theorem b_bounds (p : Shape) : 1 ≤ b p ∧ b p ≤ 2 := by
  unfold b
  constructor <;> linarith only [(p 1).2.1,(p 1).2.2]

theorem c_bound (p : Shape) : |c p| ≤ 1/2 := by
  rw [c,abs_le]
  constructor <;> linarith only [(p 2).2.1,(p 2).2.2]

theorem det_bounds (p : Shape) : 3/4 ≤ det p ∧ det p ≤ 4 := by
  obtain ⟨ha,ha'⟩ := a_bounds p
  obtain ⟨hb,hb'⟩ := b_bounds p
  have hc := pow_le_pow_left₀ (abs_nonneg _) (c_bound p) 2
  rw [sq_abs] at hc
  unfold det
  constructor
  · linarith only [mul_le_mul ha hb zero_le_one (zero_le_one.trans ha),hc]
  · linarith only [mul_le_mul ha' hb' (zero_le_one.trans hb) zero_le_two,sq_nonneg (c p)]

theorem det_pos (p : Shape) : 0 < det p := lt_of_lt_of_le (by norm_num) (det_bounds p).1

theorem continuous_det : Continuous det := by unfold det a b c; fun_prop

theorem continuous_joint_mul : Continuous (fun z : Shape × ℝ × ℝ => mul z.1 z.2) := by
  unfold mul a b c
  fun_prop

theorem continuous_joint_level : Continuous (fun z : Shape × ℝ × ℝ => level z.1 z.2) := by
  unfold level mul a b c
  fun_prop

theorem continuous_mul (p : Shape) : Continuous (mul p) :=
  continuous_joint_mul.comp (continuous_const.prodMk continuous_id)

theorem continuous_level (p : Shape) : Continuous (level p) :=
  continuous_joint_level.comp (continuous_const.prodMk continuous_id)

end ParticleReview.Location
