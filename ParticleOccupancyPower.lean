module

public import ParticleOccupancyLaw

/-! # Moving sets at a power tolerance below the population mesh

For the tolerance `1 / N ^ α` with a real exponent `α > 1`, the extra
scale is `1 + (α - 1) log N` and the log inverse tolerance divided by
this scale stays below `α / (α - 1)`. The occupancy test therefore
reduces to vanishing scaled missing volume in every fixed cut. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Real NestedSampling
namespace ParticleReview.Shrinking

variable {d : ℕ} (M : Model d) {D : ℕ → Set (Point d)}

theorem occupancy_power_population (n : ℕ) : 1 < population n := by
  unfold population
  have : (0:ℝ) ≤ n := n.cast_nonneg
  linarith

theorem occupancy_power_log_nonneg (n : ℕ) : 0 ≤ log (population n) :=
  log_nonneg (occupancy_power_population n).le

/-- The power tolerance is positive on every row, for every real exponent. -/
theorem occupancy_power_pos (α : ℝ) (n : ℕ) : 0 < 1 / population n ^ α :=
  one_div_pos.2 (rpow_pos_of_pos (zero_lt_one.trans (occupancy_power_population n)) α)

/-- The power tolerance tends to zero for every positive real exponent. -/
theorem occupancy_power_tolerance {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n => 1 / population n ^ α) atTop (𝓝 0) := by
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  exact (tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hα).comp hN)).congr
    fun n => (one_div _).symm

/-- The log inverse tolerance is `α log N`. -/
theorem occupancy_power_log (α : ℝ) (n : ℕ) :
    log (1 / (1 / population n ^ α)) = α * log (population n) := by
  rw [one_div_one_div,log_rpow (zero_lt_one.trans (occupancy_power_population n))]

/-- At exponent at least one the tolerance is at most the mesh width. -/
theorem occupancy_power_mesh {α : ℝ} (hα : 1 ≤ α) (n : ℕ) :
    population n * (1 / population n ^ α) ≤ 1 := by
  have hN := occupancy_power_population n
  rw [mul_one_div,div_le_one (rpow_pos_of_pos (zero_lt_one.trans hN) α)]
  exact (rpow_one (population n)).symm.trans_le (rpow_le_rpow_of_exponent_le hN.le hα)

/-- The extra scale at a power tolerance is `1 + (α - 1) log N`. -/
theorem occupancy_power_scale {α : ℝ} (hα : 1 ≤ α) (n : ℕ) :
    occupancyScale n (1 / population n ^ α) = 1 + (α - 1) * log (population n) := by
  rw [occupancyScale_log n (occupancy_power_pos α n),occupancy_power_log,
    max_eq_right (by nlinarith only [hα,occupancy_power_log_nonneg n])]
  ring

/-- The log inverse tolerance divided by the extra scale is bounded for `α > 1`. -/
theorem occupancy_power_ratio {α : ℝ} (hα : 1 < α) (n : ℕ) :
    log (1 / (1 / population n ^ α)) / occupancyScale n (1 / population n ^ α) ≤
      α / (α - 1) := by
  have hl := occupancy_power_log_nonneg n
  have ha : 0 < α - 1 := sub_pos.2 hα
  rw [occupancy_power_log,occupancy_power_scale hα.le,
    div_le_div_iff₀ (by nlinarith only [ha,hl]) ha]
  nlinarith only [ha,hl]

/-- At the tolerance `1 / N ^ α`, `α > 1`, a live label is in the moving
Borel set at the first uncapped strict hit with probability tending to
one exactly when, in every fixed scaled cut, `N (1 + (α - 1) log N)`
times the prior mass missing from the set tends to zero. -/
theorem gaussian_occupancy_power (hD : ∀ n, MeasurableSet (D n)) {α : ℝ} (hα : 1 < α) :
    ModePresent M (fun n => 1 / population n ^ α) D ↔ ∀ a : ℝ, 0 < a →
      Tendsto (fun n => population n * (1 + (α - 1) * log (population n)) *
        M.prior.real (occupancyOutside M (fun n => 1 / population n ^ α) D a n))
        atTop (𝓝 0) := by
  have hδ := occupancy_power_pos α
  have hd := occupancy_power_tolerance (zero_lt_one.trans hα)
  rw [gaussian_occupancy_iff M hD hδ hd 1 (.of_forall (occupancy_power_mesh hα.le)),
    occupancy_condition_full M hD hδ hd (.of_forall (occupancy_power_ratio hα))]
  simp only [occupancy_power_scale hα.le]

end ParticleReview.Shrinking
