module

public import ParticleTimeDoubleFar
public import ParticleTimeDoubleImp
public import ParticleTimeDoubleMoment
public import ParticleTimeHoldMesh

/-! # Actual moments at positive mesh ratios under a double logarithm bound

A birth from any survivor works after the cloud reaches agreement.
The geometric estimate is therefore effective above exp(c N log N),
whereas the lower tail of the completed totals is needed only up to
that level. This permits tails smaller than every inverse power of
the log threshold for the absolute log likelihood.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ} {x : Point d} {ρ : ℝ}
  (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
  (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ))
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))

include hδ hr hρ ht

/-- The late error at the square-root scale has a cubic tail. -/
theorem mesh_time_delay_tail (hlog : PriorDoubleLogTail M) :
    CubicTail (runLaw M.toSamplerData) (fun n ω =>
      |(timeDelayEvent M δ t n).indicator (fun w =>
        sqrt (population n) * (t n - firstHitTime M (δ n) n w)) ω|) := by
  obtain ⟨b,hb,h⟩ := firstHitTime_geometric M
  obtain ⟨c,hc,hf⟩ := time_double_far (runLaw M.toSamplerData)
    (X := fun n ω => stopIndex M.toSamplerData n ω (δ n))
    hb hδ hr hρ (fun n => h n (hδ n))
  obtain ⟨C,hC,hl⟩ := time_double_log M hδ hlog hc
  exact time_delay_tail_of_split M hδ (mesh_tolerance_zero hρ) ht
    (fun n => exp (c*population n*log (population n))) hC hl hf

private theorem mesh_double_tail {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1/2)
    (hpeak : p ≤ peakExponent M) (hlog : PriorDoubleLogTail M) :
    CubicTail (runLaw M.toSamplerData)
      (fun n ω => |(population n)^p * (t n - firstHitTime M (δ n) n ω)|) :=
  time_tail_of_delay M hδ ht (mesh_time_delay_tail M hδ hr hρ ht hlog)
    (time_scale_le hp') (time_fluidGap_tail M hδ (mesh_tolerance_zero hρ) ht hp hp' hpeak)

/-- Below dimension 4b the Gaussian weak limit gives both moments. -/
theorem mesh_time_gaussian_moments_of_double_log (hdim : (d:ℝ) < 4*M.b)
    (hlog : PriorDoubleLogTail M) :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => sqrt (population n) * (t n - firstHitTime M (δ n) n ω))
      (gaussianReal 0 (lateVariance M / M.evidence^2).toNNReal) id := by
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
  have hp : 1/2 ≤ peakExponent M := (le_div_iff₀ hd).mpr (by linarith only [hdim])
  obtain ⟨C,_,h⟩ := mesh_double_tail M hδ hr hρ ht (by norm_num) le_rfl hp hlog
  refine time_moments_of_tail (shrinking_time_raw M hdim hδ (mesh_tolerance_zero hρ) ht)
    (C := C) ?_
  simpa only [sqrt_eq_rpow] using h

section Peak
variable (hdim : 4*M.b ≤ (d:ℝ)) (hlog : PriorDoubleLogTail M)
include hx hdim hlog

theorem mesh_time_moments_of_double_log :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => (population n)^peakExponent M * (t n - firstHitTime M (δ n) n ω))
      (meshEndpointLaw M x hr : Measure ℝ) id := by
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
  have hp : peakExponent M ≤ 1/2 := (div_le_iff₀ hd).mpr (by linarith only [hdim])
  obtain ⟨_,_,h⟩ := mesh_double_tail M hδ hr hρ ht (peakExponent_pos M) hp le_rfl hlog
  exact time_moments_of_tail (mesh_time_law M hx hδ hr hρ ht hdim) h

theorem mesh_time_bias_variance_of_double_log :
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
      (mesh_time_moments_of_double_log M hx hδ hr hρ ht hdim hlog))

theorem mesh_time_variance_of_double_log :
    let V := variance id (meshEndpointLaw M x hr : Measure ℝ)
    0 < V ∧
    Tendsto (fun n => ((population n)^peakExponent M)^2 *
      variance (firstHitTime M (δ n) n) (runLaw M.toSamplerData n)) atTop (𝓝 V) :=
  ⟨meshEndpointLaw_variance_pos M x hr hdim,
    (TimeMoments.scale (X := fun n => firstHitTime M (δ n) n)
      (mesh_time_moments_of_double_log M hx hδ hr hρ ht hdim hlog)
      (fun _ => by unfold population; positivity)).2.2.2.2⟩

end Peak
end ParticleReview.Shrinking
