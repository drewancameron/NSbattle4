module

public import ParticleBandFluctuation
public import ParticleBandClearPrefix

/-! # Absence from a thin strip at a fixed offset

Strict clearance is approximable by a fixed prefix, so the entrance
law for that strip factors against the clearance event. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {x : Point d} {δ t : ℕ → ℝ}
variable (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
  (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))

include hx hδ hd hbig ht

theorem gaussian_band_prefix (D : ℝ) :
    FinePrefix M (fun n => {ω | currentMass M n ω
      (stopIndex M.toSamplerData n ω (δ n)) < r (t n) + D * bandWidth n (t n)}) :=
  band_clear_prefix M hδ hd ht D (rareCoefficient_mem_Ioo M x).1
    (gaussian_band_test M hx hδ hd hbig ht D) fun _ _ he hη =>
      (band_stop_increment M hδ hd hbig ht (band_offset_ratio M hδ hd hbig ht D) he hη).exists

/-- A half-open strip starting D band widths from the crossing, of prior
mass τ divided by N log(1/δ), is empty at the hit with this limiting probability. -/
theorem gaussian_band_strip (D : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    let F := (gaussianReal 0 (rareCoefficient M x).toNNReal).real (Iio D)
    Tendsto (fun n => bandAbsent M δ n (bandStrip M δ t (fun _ => D) τ n)) atTop
      (𝓝 (F + exp (-(fineRate M x * τ)) * (1 - F))) := by
  let := band_gaussian_atomless M x
  exact band_strip_of_cutoff M hx hδ hd hbig ht D hτ (measure_singleton _)
    (gaussian_band_cutoff M hx hδ hd hbig ht) (gaussian_band_prefix M hx hδ hd hbig ht D)

end ParticleReview.Shrinking
