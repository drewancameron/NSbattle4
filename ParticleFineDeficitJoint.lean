module

public import ParticleFineJoint
public import ParticleFineDeficit
public import ParticleFineTime

/-! # The strict-stop likelihood deficit and log remainder

The scaled negative log of the live mean has a power-exponential limit.
The second coordinate, the corrected log remainder scaled by the evidence,
converges independently to the centered Gaussian with late variance. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology NestedSampling Real
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ : ℕ → ℝ} {x : Point d}

theorem fine_stopMean_measurable (δ : ℕ → ℝ) (n : ℕ) :
    Measurable (stopMean M δ n) := by
  have hf : Measurable M.likelihood := M.toSamplerData.likelihood_measurable
  have h := (measurable_from_prod_countable_left
    (f := fun z : Noise M.toSamplerData n × ℕ => liveMean M.toSamplerData n z.1 z.2 M.likelihood)
    (fun k => measurable_liveMean M.toSamplerData n k hf)).comp
    (measurable_id.prodMk (measurable_stopIndex M.toSamplerData n (δ n)))
  exact h

theorem fine_stopMean_le_one (δ : ℕ → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    stopMean M δ n ω ≤ 1 := by
  unfold stopMean
  rw [← RefreshSchedule.gaussian_liveMean]
  exact liveMean_le_one ..

theorem fine_deficit_test (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n)
    (hr : Tendsto (fun n => population n * δ n) atTop (𝓝 0)) {a : ℝ} (ha : 0 < a) :
    FineTest M δ a (fun n => {ω | (population n * occupancyScale n (δ n))^peakExponent M *
      (-log (stopMean M δ n ω)) < meshPeakCoefficient M x * a^peakExponent M}) := by
  have hL := fine_geometric_scale hδ hr
  constructor
  · intro s hs hsa
    filter_upwards [fine_deficit_upper M hx hL hs hsa] with n hn
    exact fun ω => hn ω _
  intro t ht
  obtain ⟨ε,he,h⟩ := fine_deficit_lower M hx hL ha ht
  refine ⟨ε,he,?_⟩
  filter_upwards [h] with n hn
  exact fun ω hω => le_of_not_gt fun hs => not_lt_of_ge (hn ω _ hs) hω

/-- The two inputs to both time projections, with product law. -/
theorem submesh_deficit_joint (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n)
    (hr : Tendsto (fun n => population n * δ n) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω =>
      ((population n * occupancyScale n (δ n))^peakExponent M * (-log (stopMean M δ n ω)),
        sqrt (population n) * M.evidence * (log (normalizedRemainder M δ n ω) - log M.evidence)))
      atTop id (runLaw M.toSamplerData)
      (fineJointLaw M x (meshPeakCoefficient M x) (peakExponent M)) := by
  have hm (n) : Measurable (fun ω => (population n * occupancyScale n (δ n))^peakExponent M *
      (-log (stopMean M δ n ω))) :=
    (fine_stopMean_measurable M δ n).log.neg.const_mul _
  apply fine_log_joint M hδ (mesh_tolerance_zero hr) hm
  refine fine_joint_of_tests M hx hδ hr (meshPeakCoefficient_pos M x) (peakExponent_pos M)
    hm ?_ (fun _ ha => fine_deficit_test M hx hδ hr ha)
  exact fun n ω => mul_nonneg (rpow_pos_of_pos (occupancyNorm_pos ..) _).le
    (neg_nonneg.mpr (log_nonpos (stopMean_pos ..).le (fine_stopMean_le_one ..)))

end ParticleReview.Shrinking
