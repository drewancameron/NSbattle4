module

public import ParticleTimeVolumeGrowth

/-! # Volume of an expanding quadratic sublevel

The enclosing ball has radius √(3/a) exp(BN/2). The excess of one
in the final exponential rate absorbs its fixed volume coefficient.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Filter Metric NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ}

/-- Quadratic sublevels at exponential heights have at most exponential
volume for any fixed centre. -/
theorem time_energy_growth {a : ℝ} (ha : 0 < a) (z : Point d) :
    ∀ B : ℝ, 0 < B → ∃ F : ℝ, 0 < F ∧ ∀ᶠ n in atTop,
      volume {x | a * ‖x-z‖^2 ≤ 3 * exp (B * population n)} ≠ ⊤ ∧
      volume.real {x | a * ‖x-z‖^2 ≤ 3 * exp (B * population n)} ≤ exp (F * population n) := by
  intro B hB
  let C := √(3/a)^d * volume.real (ball (0 : Point d) 1)
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  refine ⟨B*d/2+1,by positivity,?_⟩
  filter_upwards [(tendsto_exp_atTop.comp hN).eventually_ge_atTop C] with n hn
  let r := √(3/a) * exp (B * population n / 2)
  have hr : 0 < r := by unfold r; positivity
  have hs : r^2 = 3 * exp (B * population n) / a := by
    unfold r
    rw [mul_pow,sq_sqrt (by positivity),← exp_nat_mul,Nat.cast_ofNat,mul_div_cancel₀ _ two_ne_zero]
    ring
  have hsub : {x | a * ‖x-z‖^2 ≤ 3 * exp (B * population n)} ⊆ closedBall z r := by
    intro x hx
    rw [mem_closedBall,dist_eq_norm]
    apply le_of_sq_le_sq _ hr.le
    rw [hs]
    exact (le_div_iff₀' ha).mpr hx
  refine ⟨measure_ne_top_of_subset hsub measure_closedBall_lt_top.ne,
    (measureReal_mono hsub measure_closedBall_lt_top.ne).trans ?_⟩
  rw [Measure.addHaar_real_closedBall volume z hr.le,finrank_euclideanSpace_fin]
  unfold r
  rw [mul_pow,← exp_nat_mul,mul_right_comm]
  refine (mul_le_mul_of_nonneg_right hn (exp_pos _).le).trans_eq ?_
  change exp (population n) * exp _ = _
  rw [← exp_add]
  congr 1
  ring

end ParticleReview.Shrinking
