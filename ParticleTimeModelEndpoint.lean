module

public import ParticleTimeModel
public import ParticleMeshLaw

/-! # A common exact crossing for the law and actual time moments -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ : ℕ → ℝ} {ρ : ℝ}

/-- The original model supplies a minimizer and the entire crossing
sequence. The appropriate alternative gives the weak law and the limits
of the actual first moment, second moment and variance. -/
theorem mesh_time_endpoint_model (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ)) :
    ∃ (x : Point d) (t : ℕ → ℝ), M.V x = 0 ∧
      (∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)) ∧
      let X := fun n ω => (population n)^(min (1/2) (peakExponent M)) *
        (t n - firstHitTime M (δ n) n ω)
      let Q : Measure ℝ := if (d:ℝ) < 4*M.b then
          gaussianReal 0 (lateVariance M / M.evidence^2).toNNReal
        else meshEndpointLaw M x hr
      ∃ _inst : IsProbabilityMeasure Q,
        TendstoInDistribution X atTop id (runLaw M.toSamplerData) Q ∧
        TimeMoments (runLaw M.toSamplerData) X Q id := by
  obtain ⟨x,hx⟩ := M.minimum_zero
  obtain ⟨t,ht,_⟩ := gaussian_stopping M hδ (mesh_tolerance_zero hρ)
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr ((by decide : 0 < 2).trans_le M.dim)
  refine ⟨x,t,hx,ht,?_⟩
  by_cases h : (d:ℝ) < 4*M.b
  · have hp : 1/2 ≤ peakExponent M := (le_div_iff₀ hd).mpr (by linarith only [h])
    simp only [ite_eq_left h,min_eq_left hp]
    refine ⟨inferInstance,?_,?_⟩
    · simpa only [sqrt_eq_rpow] using shrinking_time_raw M h hδ (mesh_tolerance_zero hρ) ht
    · simpa only [sqrt_eq_rpow] using mesh_time_gaussian_moments_model M hδ hr hρ ht h
  have hp : peakExponent M ≤ 1/2 := (div_le_iff₀ hd).mpr (by linarith only [h])
  simp only [ite_eq_right h,min_eq_right hp]
  exact ⟨inferInstance,mesh_time_law M hx hδ hr hρ ht (le_of_not_gt h),
    mesh_time_moments_model M hx hδ hr hρ ht (le_of_not_gt h)⟩

end ParticleReview.Shrinking
