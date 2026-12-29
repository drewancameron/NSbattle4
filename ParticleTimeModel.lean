module

public import ParticleTimeTravelBound
import all ParticleTimeMomentGaussian

/-! # Positive mesh moments for every model

The centering is the exact fluid crossing. The stopping time uses
the first strict test on the original, uncapped Gaussian row.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Real Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ} {x : Point d} {ρ : ℝ}

variable (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
  (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ))
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))

include hδ hr hρ ht

theorem mesh_time_transfer_model {A : Type*} [MeasurableSpace A] {Q : Measure A}
    [IsProbabilityMeasure Q] {Y : A → ℝ} {p : ℝ}
    (hp : 0 < p) (hp' : p ≤ 1/2) (hpeak : p ≤ peakExponent M)
    (hw : TendstoInDistribution (fun n ω => (population n)^p *
      (t n - firstHitTime M (δ n) n ω)) atTop Y (runLaw M.toSamplerData) Q) :
    TimeMoments (runLaw M.toSamplerData) (fun n ω => (population n)^p *
      (t n - firstHitTime M (δ n) n ω)) Q Y :=
  mesh_time_transfer_travel M hδ hr hρ ht hp hp' hpeak hw (mesh_travel_bound M hδ hr hρ)

include hx in
theorem mesh_time_moments_model (hdim : 4*M.b ≤ (d:ℝ)) :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => (population n)^peakExponent M * (t n - firstHitTime M (δ n) n ω))
      (meshEndpointLaw M x hr : Measure ℝ) id :=
  mesh_time_moments_of_travel M hx hδ hr hρ ht hdim (mesh_travel_bound M hδ hr hρ)

theorem mesh_time_gaussian_moments_model (hlt : (d:ℝ) < 4*M.b) :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => sqrt (population n) * (t n - firstHitTime M (δ n) n ω))
      (gaussianReal 0 (lateVariance M / M.evidence^2).toNNReal) id :=
  mesh_time_gaussian_moments_of_travel M hδ hr hρ ht hlt (mesh_travel_bound M hδ hr hρ)

include hx in
theorem mesh_time_bias_variance_model (hdim : 4*M.b ≤ (d:ℝ)) :
    let A := (meshRankLaw M (meshMass_pos M hr) (peakExponent_pos M) : Measure ℝ)
    let K := fun n => firstHitTime M (δ n) n
    (∀ᶠ n in atTop, MemLp (K n) 2 (runLaw M.toSamplerData n)) ∧
    Tendsto (fun n => (population n)^peakExponent M *
      (t n - ∫ ω, K n ω ∂runLaw M.toSamplerData n)) atTop
        (𝓝 (meshPeakCoefficient M x *
          ((∫ a, a ∂A) - (ρ*M.evidence)^(peakExponent M) / (peakExponent M + 1)))) ∧
    Tendsto (fun n => ((population n)^peakExponent M)^2 *
      variance (K n) (runLaw M.toSamplerData n)) atTop
        (𝓝 ((meshPeakCoefficient M x)^2 * variance id A +
          if (d:ℝ) = 4*M.b then lateVariance M / M.evidence^2 else 0)) :=
  mesh_time_bias_variance_of_travel M hx hδ hr hρ ht hdim (mesh_travel_bound M hδ hr hρ)

theorem mesh_time_gaussian_bias_variance_model (hdim : (d:ℝ) < 4*M.b) :
    let X := fun n => firstHitTime M (δ n) n
    let V := lateVariance M / M.evidence^2
    (∀ᶠ n in atTop, MemLp (X n) 2 (runLaw M.toSamplerData n)) ∧
    Tendsto (fun n => sqrt (population n) *
      (t n - ∫ ω, X n ω ∂runLaw M.toSamplerData n)) atTop (𝓝 0) ∧
    Tendsto (fun n => population n *
      ∫ ω, (t n - X n ω)^2 ∂runLaw M.toSamplerData n) atTop (𝓝 V) ∧
    Tendsto (fun n => population n *
      variance (X n) (runLaw M.toSamplerData n)) atTop (𝓝 V) := by
  have hn n : 0 < population n := by unfold population; positivity
  have hv := div_nonneg (lateVariance_pos M).le (sq_nonneg M.evidence)
  simpa only [Real.sq_sqrt (hn _).le,Real.coe_toNNReal _ hv] using
    time_gaussian_scale (mesh_time_gaussian_moments_model M hδ hr hρ ht hdim)
      (fun n => sqrt_pos.mpr (hn n))

end ParticleReview.Shrinking
