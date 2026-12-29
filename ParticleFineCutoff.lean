module

public import ParticleFineJoint
public import ParticleOccupancyCutoff

/-! # Exponential law of the maximum live rank below the mesh

The scale is N R, including the logarithmic factor R in the tolerance.
The time index throughout the cutoff law is the first strict evidence hit. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology NestedSampling Real
open scoped symmDiff
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ : ℕ → ℝ} {x : Point d} {a u : ℝ}

/-- The observed scaled maximum after the stopping replacement. -/
def fineMaximum (δ : ℕ → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  population n * occupancyScale n (δ n) *
    currentMass M n ω (stopIndex M.toSamplerData n ω (δ n))

theorem fineMaximum_measurable (δ : ℕ → ℝ) (n : ℕ) :
    Measurable (fineMaximum M δ n) :=
  (measurable_occupancy_cutoff M n (δ n)).const_mul _

theorem fineMaximum_nonneg (δ : ℕ → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    0 ≤ fineMaximum M δ n ω :=
  mul_nonneg (occupancyNorm_pos n (δ n)).le (measureReal_nonneg.trans
    (mass_live_le_currentMass M n ω _ 0))

theorem fineMaximum_test (δ : ℕ → ℝ) (a : ℝ) :
    FineTest M δ a (fun n => {ω | fineMaximum M δ n ω < a}) := by
  constructor
  · intro s _ hs
    exact Eventually.of_forall fun n ω h => ((lt_div_iff₀' (occupancyNorm_pos n _)).mp h).trans hs
  intro t ht
  refine ⟨1,one_pos,Eventually.of_forall fun n ω h => ?_⟩
  have hf := strictCount_full ((lt_div_iff₀' (occupancyNorm_pos n (δ n))).mpr
    (show fineMaximum M δ n ω < t from lt_trans h ht))
  rw [hf, div_self (by unfold population; positivity)]

theorem fine_univ : FinePrefix M (fun _ => univ) := by
  intro η he
  refine ⟨0, fun _ => univ, fun _ => MeasurableSet.univ, Eventually.of_forall fun n => ?_⟩
  simpa using he.le

theorem submesh_first_entry (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n)
    (hr : Tendsto (fun n => population n * δ n) atTop (𝓝 0))
    (ha : 0 < a) (hu : 0 < u) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real (fineEmpty M δ a u n))
      atTop (𝓝 (exp (-(fineRate M x*a*u)))) := by
  simpa only [univ_inter,mul_one] using
    fine_no_entry M (fineRate_pos M x) (fine_hazard_condition M hx) hδ hr ha hu
      (fine_univ M) (p := 1) (by simp)

/-- The strict distribution function of the scaled maximum. -/
theorem submesh_cutoff_cdf (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n)
    (hr : Tendsto (fun n => population n * δ n) atTop (𝓝 0)) (ha : 0 < a) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω | fineMaximum M δ n ω < a})
      atTop (𝓝 (1-exp (-(fineRate M x*a)))) := by
  simpa only [inter_univ,mul_one] using
    fine_transfer M (fineRate_pos M x) (fine_hazard_condition M hx) hδ hr ha
      (fine_univ M) (p := 1) (by simp) (fineMaximum_test M δ a)

/-- The limiting exponential variable is independent of corrected evidence. -/
theorem submesh_cutoff_joint (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n)
    (hr : Tendsto (fun n => population n * δ n) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω => (fineMaximum M δ n ω, sqrt (population n) *
      (normalizedRemainder M δ n ω - M.evidence))) atTop id (runLaw M.toSamplerData)
        ((fineExponential (fineRate_pos M x) : Measure ℝ).prod
          (gaussianReal 0 (lateVariance M).toNNReal)) := by
  have h := fine_joint_of_tests M hx hδ hr zero_lt_one zero_lt_one
    (fineMaximum_measurable M δ) (fineMaximum_nonneg M δ)
    (fun a _ => by simpa only [rpow_one,one_mul] using fineMaximum_test M δ a)
  have he : (fun z : ℝ => (1:ℝ) * z ^ (1:ℝ)) = id := by ext; simp
  simpa only [fineJointLaw,finePowerLaw,he,Measure.map_id] using h

end ParticleReview.Shrinking
