module

public import ParticleBandPass
public import ParticleBandDrift
public import ParticleBandLayerLimit

/-! # Nondegenerate fluctuations at the physical stop above the population mesh

All statistics use the original Gaussian sampler, observed just after
replacement at the first strict uncapped hit. The same positive variance
as in the iterated E2 limit applies along every admissible sequence. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {x : Point d} {δ t a : ℕ → ℝ}

theorem band_gaussian_atomless (x : Point d) :
    NullSingletonClass (gaussianReal 0 (rareCoefficient M x).toNNReal) :=
  nullSingletonClass_gaussianReal (toNNReal_pos.mpr (rareCoefficient_mem_Ioo M x).1).ne'

/-- The fixed-prefix law for every shrinking level with a diverging expected
initial count. The factor at J is the remaining damping beyond the prefix. -/
theorem band_discounted_clt (hx : M.V x = 0) (J : ℕ) (ha : Tendsto a atTop (𝓝 0))
    (hs : Tendsto (fun n => population n * a n) atTop atTop) :
    TendstoInDistribution (fun n => bandDiscounted M x J (a n) n) atTop id
      (runLaw M.toSamplerData) (gaussianReal 0 (bandVariance M x J).toNNReal) :=
  band_discounted_of_drift M x J ha hs (band_drift hx J ha hs)

variable (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
  (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))

include hx hδ hd hbig ht

/-- The stopped strict-total deficit has the same Gaussian limit at every
deterministic rank asymptotic to the exact crossing rank. -/
theorem gaussian_band_deficit (ha : Tendsto (fun n => a n / r (t n)) atTop (𝓝 1)) :
    TendstoInDistribution (fun n ω =>
      (a n - gridTotal (.gaussian M) (rankMark M (a n)) n ω
        (stopIndex M.toSamplerData n ω (δ n))) / bandWidth n (t n))
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 (rareCoefficient M x).toNNReal) := by
  obtain ⟨h₀,hlarge⟩ := band_level_limits M hδ hd hbig ht ha
  exact band_deficit_of_prefix M x hδ hd hbig ht ha (fun J => band_discounted_clt M hx J h₀ hlarge)

/-- At every fixed signed offset the limiting variance belongs to (0,2)
by `rareCoefficient_mem_Ioo`. -/
theorem gaussian_band_test (D : ℝ) :
    TendstoInDistribution (fun n ω =>
      (r (t n) + D * bandWidth n (t n) -
        gridTotal (.gaussian M) (rankMark M (r (t n) + D * bandWidth n (t n))) n ω
          (stopIndex M.toSamplerData n ω (δ n))) / bandWidth n (t n))
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 (rareCoefficient M x).toNNReal) :=
  gaussian_band_deficit M hx hδ hd hbig ht (band_offset_ratio M hδ hd hbig ht D)

/-- Gaussian fluctuations of the post-replacement maximum at the strict hit. -/
theorem gaussian_band_cutoff :
    TendstoInDistribution (fun n ω =>
      (currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)) - r (t n)) /
        bandWidth n (t n)) atTop id (runLaw M.toSamplerData)
      (gaussianReal 0 (rareCoefficient M x).toNNReal) := by
  let := band_gaussian_atomless M x
  exact band_cutoff_of_tests M hδ hd ht _ (gaussian_band_test M hx hδ hd hbig ht)

/-- Live labels at or above the offset level, including every tie at the level. -/
theorem gaussian_band_layer (D : ℝ) :
    TendstoInDistribution (fun n ω => sqrt (population n * r (t n)) *
      (1 - liveMean M.toSamplerData n ω (stopIndex M.toSamplerData n ω (δ n))
        (rankMark M (r (t n) + D * bandWidth n (t n)))))
      atTop (fun z => max 0 (z - D)) (runLaw M.toSamplerData)
      (gaussianReal 0 (rareCoefficient M x).toNNReal) :=
  band_layer_of_test M hδ hd ht D (gaussian_band_test M hx hδ hd hbig ht D)

end ParticleReview.Shrinking
