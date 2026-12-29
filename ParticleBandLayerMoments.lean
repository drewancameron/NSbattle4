module

public import ParticleBandLayerTail
public import ParticleTimeMomentScale

/-! # Actual live-layer moments at a fixed offset

The first strict hit is uncapped. At the exact crossing rank, the second
moment of the scaled layer converges to half the cutoff variance.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ}

variable {x : Point d} (hx : M.V x = 0)
variable (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
  (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))

include hx hδ hd hbig ht

/-- The mean, second moment and actual variance converge to those of the
positive part of the shifted Gaussian. All tied labels are included. -/
theorem gaussian_band_layer_moments (D : ℝ) :
    TimeMoments (runLaw M.toSamplerData) (fun n ω => bandLayer M δ t n ω D)
      (gaussianReal 0 (rareCoefficient M x).toNNReal) (fun z => max 0 (z - D)) := by
  obtain ⟨_,_,h⟩ := band_layer_tail M hδ hd hbig ht D
  exact time_moments_of_tail (gaussian_band_layer M hx hδ hd hbig ht D) h

/-- The fixed crossing layer has a positive limiting second moment, even
though the layer tied at the observed maximum vanishes in quadratic mean. -/
theorem gaussian_band_layer_zero_second :
    Tendsto (fun n => ∫ ω, bandLayer M δ t n ω 0 ^ 2 ∂runLaw M.toSamplerData n)
      atTop (𝓝 (rareCoefficient M x / 2)) := by
  obtain ⟨_,hi,_,h,_⟩ := gaussian_band_layer_moments M hx hδ hd hbig ht 0
  simp only [sub_zero] at hi h
  let Q := gaussianReal 0 (rareCoefficient M x).toNNReal
  change Tendsto _ _ (𝓝 (∫ z, max 0 z ^ 2 ∂Q)) at h
  have hz : MemLp id 2 Q := memLp_id_gaussianReal' _ (by simp)
  have hq : (∫ z : ℝ, z ^ 2 ∂Q) = rareCoefficient M x := by
    simpa only [Q,Pi.pow_apply,id_eq,integral_id_gaussianReal,show (0:ℝ)^2 = 0 by norm_num,
      sub_zero,Real.coe_toNNReal _ (rareCoefficient_mem_Ioo M x).1.le] using
      (variance_eq_sub hz).symm.trans variance_id_gaussianReal
  have hs : Q.map (fun z => -z) = Q := by simp only [Q,gaussianReal_map_neg,neg_zero]
  have hn : (∫ z, max 0 (-z) ^ 2 ∂Q) = ∫ z, max 0 z ^ 2 ∂Q := by
    rw [← integral_map (μ := Q) (φ := fun z => -z) (f := fun z => max 0 z ^ 2)
      (by fun_prop) (by fun_prop),hs]
  have he (z : ℝ) : max 0 (-z) ^ 2 = z ^ 2 - max 0 z ^ 2 := by
    rcases le_total 0 z with hz | hz
    · simp [max_eq_right hz,max_eq_left (neg_nonpos.mpr hz)]
    · simp [max_eq_left hz,max_eq_right (neg_nonneg.mpr hz)]
  simp_rw [he] at hn
  have hsq : Integrable (fun z => z ^ 2) Q := hz.integrable_sq
  rw [integral_sub hsq hi.integrable_sq,hq] at hn
  rwa [show rareCoefficient M x / 2 = ∫ z, max 0 z ^ 2 ∂Q by linarith only [hn]]

end ParticleReview.Shrinking
