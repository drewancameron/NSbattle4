module

public import ParticleTimeFitMoments
public import ParticleTimeFitStandard
public import ParticleTimeModel

/-! # Uncorrected time compared with its actual bias and variance

The comparison uses moments of the physical time on the same row as
the fitted quantities. The bias error is absolute on the scaled time.
The variance ratio cancels the square of the scaling factor.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ} {x : Point d} {ρ : ℝ}

/-- Absolute errors in scaled bias and in the ratio to the actual
unscaled variance. The maximum controls both on one event. -/
def meshTimeFitError (δ t : ℕ → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  let K := firstHitTime M (δ n) n
  let P := runLaw M.toSamplerData n
  let a := (population n)^peakExponent M
  max |meshFitBias M δ n ω - a * (t n - ∫ y, K y ∂P)|
    |(meshFitVariance M δ n ω / a^2) / variance K P - 1|

variable (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
  (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ))
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
  (hdim : 4*M.b ≤ (d:ℝ))

include hx hδ hr hρ ht hdim

theorem mesh_time_fit_actual (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ε ≤ meshTimeFitError M δ t n ω})
      atTop (𝓝 0) := by
  obtain ⟨_,hmean,hvar⟩ := mesh_time_bias_variance_model M hx hδ hr hρ ht hdim
  obtain ⟨_,hm,hv⟩ := meshEndpointLaw_moments M x hr hdim
  rw [← hm] at hmean
  rw [← hv] at hvar
  have hpos := meshEndpointLaw_variance_pos M x hr hdim
  have hb := ((meshFitBias_limit M hx hδ hr hρ hdim).sub
    (hmean.comp (probabilityRows_atTop M))).abs
  have hs := (meshFitVariance_limit M hx hδ hr hρ hdim).div
    (hvar.comp (probabilityRows_atTop M)) hpos.ne'
  rw [div_self hpos.ne'] at hs
  have h := hb.max (hs.sub_const 1).abs
  simp only [sub_self,abs_zero,max_self,Function.comp_def] at h
  have h' := (probabilityRows_iff M).mp h ε he
  refine h'.congr fun n => ?_
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq,sub_zero,meshTimeFitError,div_div,Pi.div_apply]
  rw [abs_of_nonneg (le_max_of_le_left (abs_nonneg _))]

/-- Standardization retains the shape of the endpoint distribution. -/
theorem mesh_time_standardized :
    let Q := (meshEndpointLaw M x hr : Measure ℝ)
    TendstoInDistribution (fun n ω =>
      ((population n)^peakExponent M * (t n - firstHitTime M (δ n) n ω) -
        meshFitBias M δ n ω) / Real.sqrt (meshFitVariance M δ n ω))
      atTop (fun y => (y - ∫ a, a ∂Q) / Real.sqrt (variance id Q))
      (runLaw M.toSamplerData) Q :=
  time_fit_standard M (meshEndpointLaw_variance_pos M x hr hdim)
    (mesh_time_law M hx hδ hr hρ ht hdim)
    (measurable_meshFitBias M hdim δ) (measurable_meshFitVariance M hdim δ)
    (meshFitBias_limit M hx hδ hr hρ hdim) (meshFitVariance_limit M hx hδ hr hρ hdim)

end ParticleReview.Shrinking
