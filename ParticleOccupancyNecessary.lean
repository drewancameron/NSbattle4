module

public import ParticleOccupancyAlgebra
public import ParticleOccupancyCuts

/-! # Necessary volume criterion for a moving set at the physical stop

A fixed positive lower bound on the miss probability excludes every
row with a substantial missing volume and bounded entrance opportunity
once the miss probability tends to zero. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ : ℕ → ℝ} {D : ℕ → Set (Point d)}

theorem occupancy_necessary (hD : ∀ n, MeasurableSet (D n))
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hmiss : ∀ a : ℝ, 0 < a → ∀ η B : ℝ, 0 < η → 0 < B →
      ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop,
        η ≤ population n * occupancyScale n (δ n) * M.prior.real (occupancyOutside M δ D a n) →
        population n * M.prior.real (occupancyInside M δ D a n) * log (1 / δ n) ≤ B →
        ε ≤ (runLaw M.toSamplerData n).real {ω |
          ∀ i, live M.toSamplerData n ω (stopIndex M.toSamplerData n ω (δ n)) i ∉ D n})
    (hm : ModePresent M δ D) : OccupancyCondition M δ D := by
  intro a ha
  refine occupancy_vanish (a := a)
    (fun n => mul_nonneg (occupancyNorm_pos n (δ n)).le measureReal_nonneg) ?_ ?_ ?_
  · filter_upwards [hd.eventually_lt_const zero_lt_one] with n hn
    have hp : 0 < population n := by unfold population; positivity
    exact mul_nonneg (mul_nonneg hp.le measureReal_nonneg)
      (log_nonneg ((one_le_div (hδ n)).mpr hn.le))
  · filter_upwards [occupancy_volume M δ hD ha] with n hn
    exact (le_add_of_nonneg_left (mul_nonneg (occupancyNorm_pos n (δ n)).le
      measureReal_nonneg)).trans_eq hn.2.2
  · intro η B hη hB
    obtain ⟨ε,hε,h⟩ := hmiss a ha η B hη hB
    unfold ModePresent at hm
    filter_upwards [h,hm.eventually_lt_const hε] with n hn hl
    exact fun hy => lt_of_not_ge fun hz => hl.not_ge (hn hy hz)

end ParticleReview.Shrinking
