module

public import ParticleBandEdge
public import ParticleBandInvert
import StoppingPath

/-! # Fixed offsets of a narrow strip in the cutoff band

A strip with fixed entrance budget has negligible length on the band
scale. If the scaled maximum has a weak limit with no atom at the
chosen offset, the two strict endpoint events have the same limit.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ}

private theorem band_offset_tail {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {D : ℝ} (hν : ν {D} = 0) {X : ∀ n, Noise M.toSamplerData n → ℝ}
    (h : TendstoInDistribution X atTop id (runLaw M.toSamplerData) ν) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω | X n ω < D}) atTop
      (𝓝 (ν.real (Iio D))) := by
  have hb : (ν.map id) (frontier (Iio D)) = 0 := by
    rwa [Measure.map_id,frontier_Iio]
  have hp := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h.tendsto hb
  change Tendsto (fun n => (runLaw M.toSamplerData n).map (X n) (Iio D))
    atTop (𝓝 ((ν.map id) (Iio D))) at hp
  rw [Measure.map_id] at hp
  apply ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hp).congr
  intro n
  rw [Function.comp_apply,Measure.map_apply_of_aemeasurable
    (h.forall_aemeasurable n) measurableSet_Iio]
  rfl

variable (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
  (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))

include hδ hd hbig ht

/-- A fixed multiple of the band width is negligible relative to the crossing rank. -/
theorem band_offset_relative (D : ℝ) :
    Tendsto (fun n => D * bandWidth n (t n) / r (t n)) atTop (𝓝 0) := by
  simpa only [mul_zero,← mul_div_assoc] using
    (band_relative (band_rank_large M hδ hd hbig ht)).const_mul D

/-- Both endpoints of a strip at offset D yield the same strict lower
tail at any continuity point D of the limiting cutoff distribution. -/
theorem band_offset_pair (D τ : ℝ) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν {D} = 0)
    (h : TendstoInDistribution (fun n ω =>
      (currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)) - r (t n)) /
        bandWidth n (t n)) atTop id (runLaw M.toSamplerData) ν) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)) <
        r (t n) + D * bandWidth n (t n)}) atTop (𝓝 (ν.real (Iio D))) ∧
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)) <
        r (t n) + D * bandWidth n (t n) + τ / (population n * log (1 / δ n))})
      atTop (𝓝 (ν.real (Iio D))) := by
  constructor
  · apply (band_offset_tail M hν h).congr
    intro n
    simp only [div_lt_iff₀ (bandWidth_pos n (t n)),sub_lt_iff_lt_add']
  let u := fun n => τ / (population n * log (1 / δ n)) / bandWidth n (t n)
  have hu : Tendsto u atTop (𝓝 0) := bandStrip_width M hδ hd hbig ht τ
  have hs : TendstoInDistribution (fun n ω =>
      (currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)) - r (t n)) /
        bandWidth n (t n) - u n) atTop id (runLaw M.toSamplerData) ν := by
    have hc (ε : ℝ) (he : 0 < ε) :
        Tendsto (fun n => runLaw M.toSamplerData n {_ω | ε ≤ |u n - 0|}) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Metric.tendsto_nhds.mp hu ε he] with n hn
      rw [Real.dist_eq,sub_zero] at hn
      simp [hn.not_ge]
    simpa only [sub_zero] using continuous_comp_slutsky_rows (Y := fun n _ => u n)
      (g := fun p : ℝ × ℝ => p.1 - p.2) (by fun_prop) h (fun _ => measurable_const) hc
  apply (band_offset_tail M hν hs).congr
  intro n
  congr 1
  ext ω
  simp only [mem_ofPred_eq,u,← sub_div,div_lt_iff₀ (bandWidth_pos n (t n))]
  constructor <;> intro hω <;> linarith only [hω]

end ParticleReview.Shrinking
