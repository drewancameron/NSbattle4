module

public import ParticleFineDeficitJoint
public import ParticleFinePivot

/-! # Physical time below the population mesh

Write J = √N/(N R)^p. For finite limiting J the uncorrected time
advance on the root-population scale is a sum of independent terms.
The same product law gives the fitted pivot. The inverse-ratio version
covers J tending to infinity with the smaller scaling (N R)^p. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling Real
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ} {x : Point d} {j : ℝ}

/-- At the exact fluid crossing, the independent contributions are the
peak coefficient times a power of an exponential and the corrected
evidence Gaussian. The first has multiplier j and the second 1/Z. -/
theorem submesh_time_law (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n)
    (hr : Tendsto (fun n => population n * δ n) atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hj : Tendsto (occupancyTimeRatio M δ) atTop (𝓝 j)) :
    TendstoInDistribution (fun n ω => sqrt (population n) * (t n - firstHitTime M (δ n) n ω))
      atTop (fun z => j*z.1 + z.2 / M.evidence) (runLaw M.toSamplerData)
        (fineJointLaw M x (meshPeakCoefficient M x) (peakExponent M)) :=
  fine_time M hδ hr ht _ (submesh_deficit_joint M hx hδ hr) hj

/-- The G3 statistic on the same run. At a positive limiting ratio its
random shift depends on the model, so the limit is no longer pivotal. -/
theorem submesh_time_pivot_law (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n)
    (hr : Tendsto (fun n => population n * δ n) atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hj : Tendsto (occupancyTimeRatio M δ) atTop (𝓝 j)) :
    TendstoInDistribution (fun n ω => stoppedTotal M (hδ n) n ω *
      (t n - firstHitTime M (δ n) n ω) /
      g3EvidenceSE M n (stopIndex M.toSamplerData n ω (δ n)) ω)
      atTop (fun z => (M.evidence*j*z.1 + z.2) / sqrt (lateVariance M))
        (runLaw M.toSamplerData)
        (fineJointLaw M x (meshPeakCoefficient M x) (peakExponent M)) :=
  fine_pivot M hδ hr _ (submesh_time_law M hx hδ hr ht hj)

/-- Here `j` denotes the limit of the inverse ratio. It multiplies the
Gaussian term on the peak scale. -/
theorem submesh_time_inverse_law (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n)
    (hr : Tendsto (fun n => population n * δ n) atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hj : Tendsto (fun n => (occupancyTimeRatio M δ n)⁻¹) atTop (𝓝 j)) :
    TendstoInDistribution (fun n ω => (population n * occupancyScale n (δ n))^peakExponent M *
      (t n - firstHitTime M (δ n) n ω)) atTop
      (fun z => z.1 + j*z.2 / M.evidence) (runLaw M.toSamplerData)
      (fineJointLaw M x (meshPeakCoefficient M x) (peakExponent M)) :=
  fine_time_inverse M hδ hr ht _ (submesh_deficit_joint M hx hδ hr) hj

/-- In the escape regime the peak scale gives a pure power of an exponential. -/
theorem submesh_time_peak_law (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n)
    (hr : Tendsto (fun n => population n * δ n) atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hj : Tendsto (occupancyTimeRatio M δ) atTop atTop) :
    TendstoInDistribution (fun n ω => (population n * occupancyScale n (δ n))^peakExponent M *
      (t n - firstHitTime M (δ n) n ω)) atTop id (runLaw M.toSamplerData)
      (finePowerLaw (fineRate_pos M x) (meshPeakCoefficient M x) (peakExponent M)) := by
  have h := submesh_time_inverse_law M hx hδ hr ht hj.inv_tendsto_atTop
  refine ⟨h.forall_aemeasurable,aemeasurable_id,?_⟩
  simpa only [fineJointLaw,zero_mul,zero_div,add_zero,Measure.map_fst_prod,
    measure_univ,one_smul,Measure.map_id] using h.tendsto

end ParticleReview.Shrinking
