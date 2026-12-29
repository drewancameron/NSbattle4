module

public import ParticleTimeMomentPrior
public import ParticleTimeMomentGaussian
public import ParticleTimeMomentMesh
public import ParticleTimeMomentSupport
public import ParticleTimeMomentSubmesh

/-! # Actual stopping-time moments on the original Gaussian row

Use the exact deterministic crossing and the first strict, uncapped
hit. A polynomial prior tail of |log L| of any positive order suffices.
The time advance is positive for early stops. `TimeMoments.scale` gives
the bias, mean squared error and actual variance of the physical time.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {x : Point d} {δ t : ℕ → ℝ} {ρ j : ℝ}

section Mesh
variable (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
  (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ))
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
  (hdim : 4*M.b ≤ (d:ℝ)) (hlog : PriorLogTail M)
include hx hr hdim hlog

include hδ hρ ht in
/-- Every positive limiting tolerance ratio, with the rank contribution
and the independent Gaussian term at the critical dimension. -/
theorem mesh_time_moments :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => (population n)^peakExponent M * (t n - firstHitTime M (δ n) n ω))
      (meshEndpointLaw M x hr : Measure ℝ) id :=
  mesh_time_moments_of_log M hx hδ hr hρ ht hdim (time_log_tail_of_prior M hδ hlog)

theorem mesh_time_exact_moments
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = ρ / population n * deadCentre M (t n)) :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => (population n)^peakExponent M *
        (t n - firstHitTime M (ρ / population n) n ω))
      (meshEndpointLaw M x hr : Measure ℝ) id := by
  have hn (n) : 0 < population n := by unfold population; positivity
  exact mesh_time_moments M hx (δ := fun n => ρ / population n)
    (fun n => div_pos hr (hn n)) hr
    (tendsto_const_nhds.congr fun n => (mul_div_cancel₀ ρ (hn n).ne').symm) ht hdim hlog

include hδ hρ ht in
/-- Separate the deterministic shift and the two independent sources of
variance. The variance on each row uses its own expectation. -/
theorem mesh_time_bias_variance :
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
  mesh_time_scale_of_delay M hx hδ hr hρ ht hdim
    ((mesh_time_moments_iff M hx hδ hr hρ ht hdim).mp
      (mesh_time_moments M hx hδ hr hρ ht hdim hlog))

include hδ hρ ht in
/-- The limiting variance is strictly positive even above dimension 4b. -/
theorem mesh_time_variance :
    let V := variance id (meshEndpointLaw M x hr : Measure ℝ)
    0 < V ∧
    Tendsto (fun n => ((population n)^peakExponent M)^2 *
      variance (firstHitTime M (δ n) n) (runLaw M.toSamplerData n)) atTop (𝓝 V) :=
  ⟨meshEndpointLaw_variance_pos M x hr hdim,
    (TimeMoments.scale (X := fun n => firstHitTime M (δ n) n)
      (mesh_time_moments M hx hδ hr hρ ht hdim hlog)
      (fun _ => by unfold population; positivity)).2.2.2.2⟩

end Mesh

section Submesh
variable (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n)
  (hr : Tendsto (fun n => population n * δ n) atTop (𝓝 0))
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
include hx hδ hr ht

theorem submesh_time_moments (hj : Tendsto (occupancyTimeRatio M δ) atTop (𝓝 j))
    (hlog : PriorLogTail M) :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => sqrt (population n) * (t n - firstHitTime M (δ n) n ω))
      (fineJointLaw M x (meshPeakCoefficient M x) (peakExponent M))
      (fun z => j*z.1 + z.2 / M.evidence) :=
  submesh_time_moments_of_log M hδ hr ht (time_log_tail_of_prior M hδ hlog) hx hj

theorem submesh_time_inverse_moments
    (hj : Tendsto (fun n => (occupancyTimeRatio M δ n)⁻¹) atTop (𝓝 j))
    (hlog : PriorLogTail M) :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => (population n * occupancyScale n (δ n))^peakExponent M *
        (t n - firstHitTime M (δ n) n ω))
      (fineJointLaw M x (meshPeakCoefficient M x) (peakExponent M))
      (fun z => z.1 + j*z.2 / M.evidence) :=
  submesh_time_inverse_moments_of_log M hδ hr ht (time_log_tail_of_prior M hδ hlog) hx hj

theorem submesh_time_peak_moments (hj : Tendsto (occupancyTimeRatio M δ) atTop atTop)
    (hlog : PriorLogTail M) :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => (population n * occupancyScale n (δ n))^peakExponent M *
        (t n - firstHitTime M (δ n) n ω))
      (finePowerLaw (fineRate_pos M x) (meshPeakCoefficient M x) (peakExponent M)) id :=
  submesh_time_peak_moments_of_log M hδ hr ht (time_log_tail_of_prior M hδ hlog) hx hj
end Submesh

section Shrinking
variable (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
include hδ hd ht

theorem shrinking_time_corrected_moments (hlog : PriorLogTail M) :
    let D := fun n ω => t n - firstHitTime M (δ n) n ω +
      log (stopMean M δ n ω / fluidLiveMean M (t n) M.likelihood)
    TimeMoments (runLaw M.toSamplerData) (fun n ω => sqrt (population n) * M.evidence * D n ω)
      (gaussianReal 0 (lateVariance M).toNNReal) id :=
  time_corrected_of_log M hδ hd ht (time_log_tail_of_prior M hδ hlog)

theorem shrinking_time_moments (hdim : (d:ℝ) < 4*M.b) (hlog : PriorLogTail M) :
    let X := fun n => firstHitTime M (δ n) n
    let V := lateVariance M / M.evidence^2
    (∀ᶠ n in atTop, MemLp (X n) 2 (runLaw M.toSamplerData n)) ∧
    Tendsto (fun n => sqrt (population n) *
      (t n - ∫ ω, X n ω ∂runLaw M.toSamplerData n)) atTop (𝓝 0) ∧
    Tendsto (fun n => population n *
      ∫ ω, (t n - X n ω)^2 ∂runLaw M.toSamplerData n) atTop (𝓝 V) ∧
    Tendsto (fun n => population n *
      variance (X n) (runLaw M.toSamplerData n)) atTop (𝓝 V) :=
  time_subcritical_scale_of_log M hδ hd ht (time_log_tail_of_prior M hδ hlog) hdim

theorem shrinking_time_vanish_moments (hdim : 4*M.b < (d:ℝ))
    (hside : Tendsto (fun n => population n * δ n) atTop atTop ∨
      Tendsto (fun n => population n * δ n) atTop (𝓝 0)) (hlog : PriorLogTail M) :
    let X := fun n => firstHitTime M (δ n) n
    let a := fun n => (population n)^(peakExponent M)
    (∀ᶠ n in atTop, MemLp (X n) 2 (runLaw M.toSamplerData n)) ∧
    Tendsto (fun n => a n * (t n - ∫ ω, X n ω ∂runLaw M.toSamplerData n)) atTop (𝓝 0) ∧
    Tendsto (fun n => (a n)^2 *
      ∫ ω, (t n - X n ω)^2 ∂runLaw M.toSamplerData n) atTop (𝓝 0) ∧
    Tendsto (fun n => (a n)^2 * variance (X n) (runLaw M.toSamplerData n)) atTop (𝓝 0) :=
  time_vanish_scale_of_log M hδ hd ht (time_log_tail_of_prior M hδ hlog) hdim hside

end Shrinking
end ParticleReview.Shrinking
