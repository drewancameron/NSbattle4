module

public import ParticleBandInside
public import ParticleFineEvidence

/-! # Entrance and corrected evidence at the same physical hit

A fixed evidence threshold can be approximated by events on a fixed
prefix. The first-visit law therefore factors against this threshold,
even for targets beyond the terminal cutoff. The live conclusion uses
the strict inner region where an earlier visit persists. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t w : ℕ → ℝ} {τ ε : ℝ} {x : Point d}
  {A : ℕ → Set (Point d)}
open ProbabilityTheory

/-- No historical visit and a lower half-line of the corrected evidence. -/
theorem gaussian_band_visit_evidence (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hA : ∀ n, MeasurableSet (A n)) (hs : ∀ᶠ n in atTop, ∀ y ∈ A n, M.mass y < 2*r (t n))
    (hτ : Tendsto (fun n => bandBudget M δ n (A n)) atTop (𝓝 τ)) (b : ℝ) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real
      ({ω | Real.sqrt (population n) *
      (normalizedRemainder M δ n ω - M.evidence) < b} ∩ {ω | ω ∈
      occupancyMissed M (A n) n (stopIndex M.toSamplerData n ω (δ n))}))
      atTop (𝓝 (exp (-(fineRate M x * τ)) *
        (gaussianReal 0 (lateVariance M).toNNReal).real (Iio b))) :=
  band_visit_joint M hx hδ hd hbig ht hA hs hτ
    (fun he => fine_evidence_prefix M hδ hd b he) (fine_gaussian_cdf M hδ hd b)

/-- Live absence and a lower half-line of the corrected evidence. -/
theorem gaussian_band_absent_evidence (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hw : Tendsto w atTop atTop) (hA : ∀ n, MeasurableSet (A n))
    (hs : ∀ᶠ n in atTop, ∀ y ∈ A n, M.mass y < r (t n) - w n * bandWidth n (t n))
    (hτ : Tendsto (fun n => bandBudget M δ n (A n)) atTop (𝓝 τ)) (b : ℝ) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real
      ({ω | Real.sqrt (population n) *
      (normalizedRemainder M δ n ω - M.evidence) < b} ∩ {ω | ∀ i,
      live M.toSamplerData n ω (stopIndex M.toSamplerData n ω (δ n)) i ∉ A n}))
      atTop (𝓝 (exp (-(fineRate M x * τ)) *
        (gaussianReal 0 (lateVariance M).toNNReal).real (Iio b))) :=
  band_inside_joint M hx hδ hd hbig ht hw hA hs hτ
    (fun he => fine_evidence_prefix M hδ hd b he) (fine_gaussian_cdf M hδ hd b)

end ParticleReview.Shrinking
