module

public import ParticleTimeVolumeGrowth
public import ParticleTimeFreePower

/-! # The exceptional initial volume at the mesh scale

The chance that all initial volumes exceed exp(N) is a population
power. A finite logarithmic moment at twice the cutoff coefficient
suffices for its contribution to vanish.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {c p : ℝ}

/-- The squared cutoff times the all-label miss probability vanishes. -/
theorem time_volume_power_of_tail (K : ℝ)
    (ht : Tendsto (fun n => (population n)^(2*c) *
      M.prior.real {x | exp (population n) ≤ timeVolume M x}) atTop (𝓝 0)) :
    Tendsto (fun n => timeMeshBound c K n ^ 2 *
      (M.prior.real {x | exp (population n) ≤ timeVolume M x})^(n+2)) atTop (𝓝 0) :=
  timeMeshBound_mul_pow K (fun _ => measureReal_nonneg) ht

/-- The tail follows from a single logarithmic moment of the volume. -/
theorem timeVolume_tail_of_log (hc : 0 < c) (hp : 2*c ≤ p)
    (hi : Integrable (fun x => (log (1+timeVolume M x))^p) M.prior) :
    Tendsto (fun n => (population n)^(2*c) *
      M.prior.real {x | exp (population n) ≤ timeVolume M x}) atTop (𝓝 0) :=
  time_prior_tail_of_log M (measurable_timeVolume M) (timeVolume_nonneg M) hc hp hi

end ParticleReview.Shrinking
