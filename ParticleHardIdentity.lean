module

public import ParticleGatePlane

/-! # Off-diagonal support identifies the tapered kernel

The taper accepts with probability at most 1/8. Every measurable destination
set containing its seed therefore has positive mass for every shape. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace ParticleReview.Hard
open CurvedRidge

theorem taper_rejection (p : Gate.Shape) {a : ℝ × ℝ} {V : Set (ℝ × ℝ)}
    (hV : MeasurableSet V) (ha : a ∈ V) :
    ENNReal.ofReal (7/8) ≤ planeMove p a V := by
  have hb (u v : ℝ) : (Gate.ballChance p u v : ℝ) ≤ 1/8 := by
    have hl : (1:ℝ)/4 ≤ (Gate.chance p u v : ℝ) := (Gate.chance_bounds p u v).1
    change max 0 (3/8 - (Gate.chance p u v : ℝ)) ≤ 1/8
    exact max_le (by norm_num) (by linarith only [hl])
  rw [planeMove, Gate.kernel_apply_set _ _ _ _ hV, indicator_of_mem ha, Kernel.const_apply]
  refine le_trans ?_ le_add_self
  calc
    ENNReal.ofReal (7/8) = ∫⁻ _ : ℝ × ℝ, ENNReal.ofReal (7/8) ∂prior := by
      rw [lintegral_const, measure_univ, mul_one]
    _ ≤ _ := by
      refine lintegral_mono fun b => ENNReal.ofReal_le_ofReal ?_
      rw [ballGate, Gate.ball_apply]
      linarith only [hb (a.1 - b.1) (a.2 - b.2)]

/-- The exceptional set of seeds may depend on the open set under test. -/
theorem plane_identifies {p q : Gate.Shape}
    (h : ∀ V : Set (ℝ × ℝ), IsOpen V → ∀ᵐ a ∂prior, a ∉ V →
      (0 < planeMove p a V ↔ 0 < planeMove q a V)) : p = q := by
  apply plane_support_identifies
  intro V hV
  filter_upwards [h V hV] with a he
  by_cases ha : a ∈ V
  · have hp : 0 < ENNReal.ofReal (7/8) := ENNReal.ofReal_pos.mpr (by norm_num)
    exact iff_of_true (hp.trans_le (taper_rejection p hV.measurableSet ha))
      (hp.trans_le (taper_rejection q hV.measurableSet ha))
  exact he ha

end ParticleReview.Hard
