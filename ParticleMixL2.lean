module

public import ParticleMixRandomTime
public import ParticleMixCovariance

/-! # Mixture proposals fitted from square-integrable coordinates

A second moment of each coordinate makes all the fitted first and second
moments integrable. The two-coordinate rule uses a fixed positive ridge
even at a singular empirical covariance. Neither the Gaussian comparison
nor consistency of the next weight needs fourth moments of the features. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} {E : Type*} [MeasurableSpace E]
    {π : Measure E} {x y z L : E → ℝ} {K : Bool → Fin M.T → Kernel E E} {τ : ℝ}

namespace Mix

theorem integrable_varianceFeatures [IsFiniteMeasure π] (bx : MemLp x 2 π) :
    ∀ i, Integrable (varianceFeatures x i) π := by
  intro i
  unfold varianceFeatures
  split
  · exact bx.integrable (by norm_num)
  · exact bx.integrable_sq

theorem Covariance.integrable_features [IsFiniteMeasure π] (bx : MemLp x 2 π)
    (by' : MemLp y 2 π) : ∀ i, Integrable (features x y i) π := by
  intro i
  fin_cases i
  · exact bx.integrable (by norm_num)
  · exact by'.integrable (by norm_num)
  · exact bx.integrable_sq
  · exact by'.integrable_sq
  · exact bx.integrable_mul by'

end Mix

namespace Menu.Lift
open Mix
variable [IsProbabilityMeasure π] [MeasurableEq E] {D : Lift M π z K}

/-- The clipped scalar-variance weight allows unbounded coordinates. -/
theorem MixInference.compare_variance_L2 (h : D.MixInference L) (hx : Measurable x)
    (bx : MemLp x 2 π) :
    D.MixComparison L (Mix.fit z D.measurable_rank (varianceFeatures x)
      (measurable_varianceFeatures hx) varianceWeight continuous_varianceWeight)
      (value π z (varianceFeatures x) varianceWeight) :=
  h.compare_integrable (measurable_varianceFeatures hx)
    (integrable_varianceFeatures bx) continuous_varianceWeight

open Mix.Covariance

/-- One physical covariance fit for all fixed positive tolerances. -/
theorem MixInference.compare_covariance_L2 (h : D.MixInference L)
    (hx : Measurable x) (hy : Measurable y) (bx : MemLp x 2 π) (by' : MemLp y 2 π)
    (hτ : 0 < τ) :
    D.MixComparison L (Mix.fit z D.measurable_rank (features x y)
      (measurable_features hx hy) (weight hτ) (continuous_weight hτ))
      (value π z (features x y) (weight hτ)) :=
  h.compare_integrable (measurable_features hx hy)
    (integrable_features bx by') (continuous_weight hτ)

/-- The next weight after the strict hit converges to the regularized
cross covariance formula for the deterministic cut. -/
theorem covariance_weight_stopped_L2 (D : Lift M π z K) {i : ℝ → Mix.Weight} {δ t : ℝ}
    (hx : Measurable x) (hy : Measurable y) (bx : MemLp x 2 π) (by' : MemLp y 2 π)
    (hτ : 0 < τ) (stop : D.MixStopped L i δ t) (ε : ℝ) (hε : 0 < ε) :
    let C := Mix.fit z D.measurable_rank (features x y) (measurable_features hx hy)
      (weight hτ) (continuous_weight hτ)
    Tendsto (fun n => targetLaw M π n {ζ |
      ε ≤ |(D.nextWeight C n ζ (D.mixed.targetIndex C L δ n ζ) : ℝ) -
        (1/2 + cutCov π z x y t / (τ + (spreadAt π z x t + spreadAt π z y t)))|})
      atTop (𝓝 0) := by
  rw [← value_eq_L2 D hx hy bx by' hτ stop.positive.le]
  exact D.fit_weight_stopped (measurable_features hx hy)
    (integrable_features bx by') (continuous_weight hτ) stop ε hε

end Menu.Lift
end ParticleReview
