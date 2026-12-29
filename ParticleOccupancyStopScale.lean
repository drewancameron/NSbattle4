module

public import ParticleLateRareStop

/-! # Extra cutoff scale at shrinking tolerances -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling Real
namespace ParticleReview.Shrinking

/-- Extra scale for a strict evidence tolerance δ on row n. -/
def occupancyScale (n : ℕ) (δ : ℝ) : ℝ :=
  1 + max 0 (log (1 / (population n * δ)))

theorem one_le_occupancyScale (n : ℕ) (δ : ℝ) : 1 ≤ occupancyScale n δ :=
  le_add_of_nonneg_right (le_max_left ..)

theorem occupancyScale_pos (n : ℕ) (δ : ℝ) : 0 < occupancyScale n δ :=
  zero_lt_one.trans_le (one_le_occupancyScale n δ)

theorem occupancyScale_log (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    occupancyScale n δ = 1 + max 0 (log (1 / δ) - log (population n)) := by
  rw [occupancyScale,mul_comm,← div_div,
    Real.log_div (by positivity) (by unfold population; positivity)]

end ParticleReview.Shrinking
