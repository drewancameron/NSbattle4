module

public import ParticleFineLaw
public import ParticleShrinkingGaussian

/-! # Time and the fitted statistic at a common exact crossing -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling Real
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ : ℕ → ℝ} {x : Point d} {j : ℝ}

/-- Choose an exact deterministic crossing on each row. Both limits use
these crossings, the original strict stop and the same product measure. -/
theorem submesh_endpoint (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n)
    (hr : Tendsto (fun n => population n * δ n) atTop (𝓝 0))
    (hj : Tendsto (occupancyTimeRatio M δ) atTop (𝓝 j)) :
    let ν := fineJointLaw M x (meshPeakCoefficient M x) (peakExponent M)
    ∃ t : ℕ → ℝ,
      (∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)) ∧
      TendstoInDistribution (fun n ω => sqrt (population n) *
        (t n - firstHitTime M (δ n) n ω))
        atTop (fun z => j*z.1 + z.2 / M.evidence) (runLaw M.toSamplerData) ν ∧
      TendstoInDistribution (fun n ω => stoppedTotal M (hδ n) n ω *
        (t n - firstHitTime M (δ n) n ω) /
        g3EvidenceSE M n (stopIndex M.toSamplerData n ω (δ n)) ω)
        atTop (fun z => (M.evidence*j*z.1 + z.2) / sqrt (lateVariance M))
        (runLaw M.toSamplerData) ν := by
  obtain ⟨t,ht,_⟩ := gaussian_stopping M hδ (mesh_tolerance_zero hr)
  exact ⟨t,ht,submesh_time_law M hx hδ hr ht hj,submesh_time_pivot_law M hx hδ hr ht hj⟩

end ParticleReview.Shrinking
