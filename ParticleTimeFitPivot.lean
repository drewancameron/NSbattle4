module

public import ParticleMeshRankAtomless
public import ParticleTimeFitMoments
public import ParticleTimeFitParameter
public import ParticleTimeFitTest
public import ParticleTimeFitSlutsky
import StoppedPathDelta

/-! # A uniform pivot for uncorrected time at positive mesh ratios

The input is the raw signed error at the crossing being tested. Read the
upper tail of the fitted law, with the model's rank table and an independent
standard normal integrated out. No extra random draw is used on the row.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ} {x : Point d} {ρ : ℝ}

/-- Coordinates are log mass, log peak coefficient and Gaussian scale. -/
def meshFitLaw : ℝ × ℝ × ℝ → ProbabilityMeasure ℝ :=
  timeFitLaw (fun u => meshRankLaw M u.property (peakExponent_pos M)) (peakExponent M)

theorem meshFitLaw_continuous : Continuous (meshFitLaw M) :=
  timeFitLaw_continuous _ (meshRankLaw_continuous M (peakExponent_pos M))

theorem meshFitLaw_atomless (hdim : 4*M.b ≤ (d:ℝ)) (z : ℝ × ℝ × ℝ) :
    NullSingletonClass (meshFitLaw M z : Measure ℝ) :=
  timeFitLaw_atomless _ (R := fun u => meshRankLaw M u.property (peakExponent_pos M))
    (fun u => meshRankLaw_atomless M u.property (peakExponent_pos M) (timeFit_power_le M hdim)) z

theorem meshEndpointLaw_atomless (x : Point d) (hr : 0 < ρ) (hdim : 4*M.b ≤ (d:ℝ)) :
    NullSingletonClass (meshEndpointLaw M x hr : Measure ℝ) := by
  rw [← timeFitLaw_endpoint M x hr]
  exact meshFitLaw_atomless M hdim _

/-- The fitted survival probability of the observed, uncorrected error. -/
def meshTimeUpper (δ t : ℕ → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  (meshFitLaw M (timeFitEstimate M δ n ω) : Measure ℝ).real
    (Ioi ((population n)^peakExponent M * (t n - firstHitTime M (δ n) n ω)))

theorem meshTimeUpper_continuous (hdim : 4*M.b ≤ (d:ℝ)) :
    Continuous (fun z : ℝ × (ℝ × ℝ × ℝ) => (meshFitLaw M z.2 : Measure ℝ).real (Ioi z.1)) :=
  time_fit_upper_continuous _ (meshFitLaw_continuous M) (meshFitLaw_atomless M hdim)

theorem measurable_meshTimeUpper (hdim : 4*M.b ≤ (d:ℝ)) (δ t : ℕ → ℝ) (n : ℕ) :
    Measurable (meshTimeUpper M δ t n) := by
  have hm := ((measurable_firstHitTime M (δ n) n).const_sub (t n)).const_mul
    ((population n)^peakExponent M)
  have h := (meshTimeUpper_continuous M hdim).measurable.comp
    (hm.prodMk (measurable_timeFitEstimate M δ n))
  exact h

private theorem time_upper_transfer {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {X : ∀ n, Noise M.toSamplerData n → ℝ} {f : ℝ → ℝ}
    (h : TendstoInDistribution X atTop f (runLaw M.toSamplerData) Q)
    (he : Q.map f = unitDraw) :
    TendstoInDistribution X atTop id (runLaw M.toSamplerData) unitDraw := by
  refine ⟨h.forall_aemeasurable,aemeasurable_id,?_⟩
  convert h.tendsto using 2
  exact congrArg nhds (Subtype.ext (Measure.map_id.trans he.symm))

theorem mesh_time_upper (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hdim : 4*M.b ≤ (d:ℝ)) :
    TendstoInDistribution (meshTimeUpper M δ t) atTop id (runLaw M.toSamplerData) unitDraw := by
  let Q := (meshEndpointLaw M x hr : Measure ℝ)
  have h := time_fit_slutsky M (meshTimeUpper_continuous M hdim)
    (mesh_time_law M hx hδ hr hρ ht hdim) (measurable_timeFitEstimate M δ)
    (timeFitEstimate_limit M hx hδ hr hρ)
  have hQ : meshFitLaw M (timeFitParameter M x ρ) = meshEndpointLaw M x hr :=
    timeFitLaw_endpoint M x hr
  have : NullSingletonClass Q := meshEndpointLaw_atomless M x hr hdim
  have hmap : Q.map (fun a => (meshFitLaw M (timeFitParameter M x ρ) : Measure ℝ).real
      (Ioi a)) = unitDraw := by
    rw [hQ]
    exact (time_fit_upper_law Q).map_eq
  exact time_upper_transfer M h hmap

end ParticleReview.Shrinking
