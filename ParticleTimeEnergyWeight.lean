module

public import Challenge
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! # Polynomial weights for Gaussian proposals

The original proposal integrates every nonnegative real power of one
plus the increment norm. For a prior with a polynomial first marginal
and a Gaussian second marginal, the ratio of the polynomial factors is
bounded by a fourth power of the increment size.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ}

/-- Every nonnegative power is integrable for the Gaussian increment. -/
theorem energy_weight_integrable (M : Model d) {k : ℝ} (hk : 0 ≤ k) :
    Integrable (fun g => (1+‖g‖)^k) M.proposal := by
  rcases hk.eq_or_lt with he|hp
  · rw [← he]
    simp
  let n := ⌈k⌉₊
  have hn : 0 < n := Nat.ceil_pos.mpr hp
  have hm : MemLp id (n:ENNReal) M.proposal := by
    change MemLp id (n:ENNReal) (multivariateGaussian (0 : Point d) M.S)
    exact IsGaussian.memLp_id _ _ (by simp)
  have hi := ((memLp_const (1:ℝ)).add hm.norm).integrable_norm_pow hn.ne'
  refine hi.mono' ((measurable_const.add measurable_norm).pow_const k).aestronglyMeasurable
    (ae_of_all _ fun g => ?_)
  change ‖(1+‖g‖)^k‖ ≤ ‖(1+‖g‖)‖^n
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  exact (rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (norm_nonneg g))
    (Nat.le_ceil k)).trans_eq (rpow_natCast _ n)

private theorem weight_example_ratio (x y : Point 2) :
    (1+(y 0)^2)^(-2:ℤ) ≤ (1+(x 0)^2)^(-2:ℤ) * (4*(1+‖y-x‖)^(4:ℝ)) := by
  have hd : (y 0-x 0)^2 ≤ ‖y-x‖^2 := by
    have hd' := pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (y-x) 0) 2
    rw [Real.norm_eq_abs,sq_abs] at hd'
    exact hd'
  have hu : 1+(x 0)^2 ≤ 2*(1+(y 0)^2)*(1+‖y-x‖)^2 := by
    nlinarith only [hd,sq_nonneg (2*y 0 - x 0),norm_nonneg (y-x),
      mul_nonneg (sq_nonneg (y 0)) (norm_nonneg (y-x)),
      mul_nonneg (sq_nonneg (y 0)) (sq_nonneg ‖y-x‖)]
  have hs := pow_le_pow_left₀ (by positivity) hu 2
  rw [zpow_neg,zpow_neg,show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,rpow_natCast]
  norm_num
  field_simp
  linarith only [hs]

/-- The polynomial marginal costs only a weight in the proposal
increment. The Gaussian marginal gives the energy difference. -/
theorem energy_weight_example (M : Model 2) {c : ℝ} (hc : 0 < c)
    (hp : ∀ x, M.p x = c * (1+(x 0)^2)^(-2:ℤ) * exp (-(x 1)^2)) :
    ∀ x y : Point 2, M.p y ≤ M.p x *
      ((4*(1+‖y-x‖)^(4:ℝ)) * exp ((x 1)^2-(y 1)^2)) := by
  intro x y
  rw [hp x,hp y]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (weight_example_ratio x y) hc.le) (exp_pos _).le).trans_eq ?_
  have he : exp (-(y 1)^2) = exp (-(x 1)^2) * exp ((x 1)^2-(y 1)^2) := by
    rw [← exp_add]
    congr 1
    ring
  rw [he]
  ring

end ParticleReview.Shrinking
