module

public import ParticleTimeModel
public import ParticleTimeTravelAbove

/-! # Moment transfer at and above the population mesh

An eventual positive lower bound on the mesh ratio suffices.
The ratio need not converge.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ} {ρ : ℝ}

theorem mesh_travel_exact (hr : 0 < ρ) : MeshTravelBound M (fun n => ρ / population n) := by
  have hn (n : ℕ) : 0 < population n := by unfold population; positivity
  exact mesh_travel_bound M (fun n => div_pos hr (hn n)) hr
    (tendsto_const_nhds.congr fun n => (mul_div_cancel₀ ρ (hn n).ne').symm)

theorem above_time_transfer_model (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hr : 0 < ρ) (hlow : ∀ᶠ n in atTop, ρ ≤ population n * δ n)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    {A : Type*} [MeasurableSpace A] {Q : Measure A} [IsProbabilityMeasure Q]
    {Y : A → ℝ} {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1/2) (hpeak : p ≤ peakExponent M)
    (hw : TendstoInDistribution (fun n ω => (population n)^p *
      (t n - firstHitTime M (δ n) n ω)) atTop Y (runLaw M.toSamplerData) Q) :
    TimeMoments (runLaw M.toSamplerData) (fun n ω => (population n)^p *
      (t n - firstHitTime M (δ n) n ω)) Q Y :=
  above_time_transfer_of_travel M hδ hd hr hlow ht hp hp' hpeak hw
    (mesh_travel_exact M hr)

theorem above_time_gaussian_moments_model (hδ : ∀ n, 0 < δ n)
    (hd : Tendsto δ atTop (𝓝 0)) (hr : 0 < ρ)
    (hlow : ∀ᶠ n in atTop, ρ ≤ population n * δ n)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hdim : (d:ℝ) < 4*M.b) :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => sqrt (population n) * (t n - firstHitTime M (δ n) n ω))
      (gaussianReal 0 (lateVariance M / M.evidence^2).toNNReal) id :=
  above_time_gaussian_moments_of_travel M hδ hd hr hlow ht hdim
    (mesh_travel_exact M hr)

theorem above_time_vanish_model (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hdim : 4*M.b < (d:ℝ)) (hbig : Tendsto (fun n => population n * δ n) atTop atTop) :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => (population n)^(peakExponent M) * (t n - firstHitTime M (δ n) n ω))
      (gaussianReal 0 0) id :=
  above_time_vanish_of_travel M hδ hd one_pos ht hdim hbig
    (mesh_travel_exact M one_pos)

end ParticleReview.Shrinking
