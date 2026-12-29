module

public import ParticleTimeVolumeGrowth
import PolarSublevel

/-! # A finite region for each population

The region contains a ball around the origin and all points whose
prior density clears a small threshold. Each part has volume at most
a fixed constant times exp(N/2).
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Filter NestedSampling Metric
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

/-- Keep every point that is close enough or has enough prior density. -/
def timeRegion (n : ℕ) : Set (Point d) :=
  {x | ‖x‖ ≤ exp (population n / (2*d)) ∨ exp (-(population n) / 2) ≤ M.p x}

private theorem timeRegion_eq (n : ℕ) :
    timeRegion M n = closedBall 0 (exp (population n / (2*d))) ∪
      {x | exp (-(population n) / 2) ≤ M.p x} := by
  ext x
  simp [timeRegion]

theorem measurableSet_timeRegion (n : ℕ) : MeasurableSet (timeRegion M n) := by
  rw [timeRegion_eq]
  exact measurableSet_closedBall.union
    (measurableSet_le measurable_const M.p_smooth.continuous.measurable)

theorem timeRegion_finite (n : ℕ) : volume (timeRegion M n) ≠ ⊤ := by
  rw [timeRegion_eq]
  exact measure_union_ne_top measure_closedBall_lt_top.ne
    (M.integrable_priorDensity.measure_ge_lt_top (exp_pos _)).ne

/-- The entire region eventually takes at most half of exp(N). -/
theorem timeRegion_bound :
    ∀ᶠ n in atTop, volume.real (timeRegion M n) ≤ exp (population n) / 2 := by
  let w := volume.real (ball (0 : Point d) 1)
  let C := ∫ x, M.p x
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have ht := tendsto_exp_atTop.comp (hN.atTop_div_const (by norm_num : (0:ℝ) < 2))
  filter_upwards [ht.eventually_ge_atTop (2 * (w+C))] with n hn
  change 2 * (w+C) ≤ exp (population n / 2) at hn
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
  have hball : volume.real (closedBall (0 : Point d) (exp (population n / (2*d)))) =
      exp (population n / 2) * w := by
    rw [Measure.addHaar_real_closedBall volume _ (exp_pos _).le,finrank_euclideanSpace_fin,
      ← exp_nat_mul, show (d:ℝ)*(population n / (2*d)) = population n / 2 by field_simp]
  have hp : volume.real {x | exp (-(population n) / 2) ≤ M.p x} ≤
      exp (population n / 2) * C := by
    have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all volume fun x => (M.p_pos x).le)
      M.integrable_priorDensity (exp (-(population n) / 2))
    rw [neg_div,exp_neg,inv_mul_le_iff₀ (exp_pos _)] at hm
    rw [neg_div,exp_neg]
    exact hm
  rw [timeRegion_eq]
  refine (measureReal_union_le ..).trans ((add_le_add hball.le hp).trans ?_)
  rw [← mul_add]
  calc
    _ ≤ exp (population n / 2) * (exp (population n / 2) / 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hn]) (exp_pos _).le
    _ = _ := by rw [← mul_div_assoc,← exp_add,add_halves]

end ParticleReview.Shrinking
