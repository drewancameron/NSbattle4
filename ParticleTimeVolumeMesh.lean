module

public import ParticleTimeVolumeWindow
public import ParticleTimeVolumePower

/-! # Actual mesh moments via the geometry of strict likelihood superlevels

Use the same physical time and exact deterministic crossing as for the
weak limits. A single prior tail estimate on either the superlevel
volume or the absolute log likelihood suffices. In particular no extra
prior hypothesis is needed for radial potentials of arbitrary growth.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Real Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ} {x : Point d} {ρ : ℝ}

/-- Two sufficient tests at a single exponent determined by the attempt count. -/
def MeshTimeTail : Prop :=
  Tendsto (fun n => (population n)^(2 * meshTieCost M) *
    M.prior.real {x | exp (population n) ≤ timeVolume M x}) atTop (𝓝 0) ∨
  Tendsto (fun n => (population n)^(2 * meshTieCost M) *
    M.prior.real {x | exp (population n) ≤ |log (M.likelihood x)|}) atTop (𝓝 0)

theorem meshTimeTail_of_log_volume
    (hi : Integrable (fun x => (log (1+timeVolume M x))^(2 * meshTieCost M)) M.prior) :
    MeshTimeTail M :=
  Or.inl (timeVolume_tail_of_log M (meshTieCost_pos M) le_rfl hi)

theorem meshTimeTail_of_double_log
    (hi : Integrable (fun x => (log (1+|log (M.likelihood x)|))^(2 * meshTieCost M)) M.prior) :
    MeshTimeTail M :=
  Or.inr (time_free_prior_power M (meshTieCost_pos M) le_rfl hi)

theorem meshTimeTail_of_growth (h : ∃ C s : ℝ, 0 < C ∧ 0 < s ∧
    ∀ y, timeVolume M y ≤ C*(1+‖y‖^2)^s) : MeshTimeTail M :=
  Or.inl (timeVolume_tail_of_growth M h)

theorem meshTimeTail_of_eccentricity {k : ℝ} (hk : 0 < k)
    (h : ∀ y z, M.V y < M.V z → ‖y-x‖ ≤ k * ‖z-x‖) : MeshTimeTail M :=
  meshTimeTail_of_growth M (timeVolume_growth_of_eccentricity M hk h)

theorem meshTimeTail_of_radial (h : ∀ y z, ‖y-x‖ ≤ ‖z-x‖ → M.V y ≤ M.V z) :
    MeshTimeTail M :=
  meshTimeTail_of_growth M (timeVolume_growth_of_radial M h)

variable (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
  (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ))
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))

include hδ hr hρ ht

/-- Transfer any weak time law on a power scale up to the smaller of
the peak and Gaussian exponents. -/
theorem mesh_time_transfer {A : Type*} [MeasurableSpace A] {Q : Measure A}
    [IsProbabilityMeasure Q] {Y : A → ℝ} {p : ℝ}
    (hp : 0 < p) (hp' : p ≤ 1/2) (hpeak : p ≤ peakExponent M)
    (hw : TendstoInDistribution (fun n ω => (population n)^p *
      (t n - firstHitTime M (δ n) n ω)) atTop Y (runLaw M.toSamplerData) Q)
    (h : MeshTimeTail M) :
    TimeMoments (runLaw M.toSamplerData) (fun n ω => (population n)^p *
      (t n - firstHitTime M (δ n) n ω)) Q Y := by
  rcases h with hv|hl
  · obtain ⟨a,K,_,_,h⟩ := mesh_time_volume_criterion M hδ hr hρ ht hp hp' hpeak hw
    refine h.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (time_volume_power_of_tail M K hv) (fun _ => integral_nonneg fun _ => sq_nonneg _) ?_)
    intro n
    refine (time_volume_second_bound M hδ a K n _ (measurable_timeVolumeWindow M δ t a K n)
      inter_subset_left hp').trans ?_
    exact mul_le_mul_of_nonneg_left (timeVolumeWindow_prob M δ t a K n) (sq_nonneg _)
  obtain ⟨K,hK,hfar⟩ := firstHitTime_mesh_far M hδ hr hρ
  exact (time_moments_iff_window M hδ (mesh_tolerance_zero hρ) ht hp hp' hpeak hfar hw 2).mpr
    (time_free_window_vanish M hδ (mesh_tolerance_zero hρ) ht hp' (meshTieCost_pos M).le hK.le hl)

theorem mesh_time_gaussian_moments_of_tail (hdim : (d:ℝ) < 4*M.b) (h : MeshTimeTail M) :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => sqrt (population n) * (t n - firstHitTime M (δ n) n ω))
      (gaussianReal 0 (lateVariance M / M.evidence^2).toNNReal) id := by
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
  have hp : 1/2 ≤ peakExponent M := (le_div_iff₀ hd).mpr (by linarith only [hdim])
  simp only [sqrt_eq_rpow]
  exact mesh_time_transfer M hδ hr hρ ht (by norm_num) le_rfl hp
    (by simpa only [sqrt_eq_rpow] using shrinking_time_raw M hdim hδ (mesh_tolerance_zero hρ) ht) h

theorem mesh_time_gaussian_moments_radial (hdim : (d:ℝ) < 4*M.b)
    (h : ∀ y z, ‖y-x‖ ≤ ‖z-x‖ → M.V y ≤ M.V z) :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => sqrt (population n) * (t n - firstHitTime M (δ n) n ω))
      (gaussianReal 0 (lateVariance M / M.evidence^2).toNNReal) id :=
  mesh_time_gaussian_moments_of_tail M hδ hr hρ ht hdim (meshTimeTail_of_radial M h)

variable (hdim : 4*M.b ≤ (d:ℝ))
include hx hdim

/-- The original assumptions alone reduce the problem to one bounded
interval of delays, with a restriction on every original label. -/
theorem mesh_time_moments_iff_volume_window :
    ∃ a K : ℝ, 0 < a ∧ 0 < K ∧
    (TimeMoments (runLaw M.toSamplerData)
      (fun n ω => (population n)^peakExponent M * (t n - firstHitTime M (δ n) n ω))
      (meshEndpointLaw M x hr : Measure ℝ) id ↔
    Tendsto (fun n => ∫ ω, ((timeVolumeWindow M δ t a K n).indicator (fun w =>
      (population n)^peakExponent M * (t n - firstHitTime M (δ n) n w)) ω)^2
        ∂runLaw M.toSamplerData n) atTop (𝓝 0)) := by
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
  have hp : peakExponent M ≤ 1/2 := (div_le_iff₀ hd).mpr (by linarith only [hdim])
  exact mesh_time_volume_criterion M hδ hr hρ ht (peakExponent_pos M) hp le_rfl
    (mesh_time_law M hx hδ hr hρ ht hdim)

theorem mesh_time_moments_of_tail (h : MeshTimeTail M) :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => (population n)^peakExponent M * (t n - firstHitTime M (δ n) n ω))
      (meshEndpointLaw M x hr : Measure ℝ) id := by
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
  have hp : peakExponent M ≤ 1/2 := (div_le_iff₀ hd).mpr (by linarith only [hdim])
  exact mesh_time_transfer M hδ hr hρ ht (peakExponent_pos M) hp le_rfl
    (mesh_time_law M hx hδ hr hρ ht hdim) h

theorem mesh_time_moments_radial (h : ∀ y z, ‖y-x‖ ≤ ‖z-x‖ → M.V y ≤ M.V z) :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => (population n)^peakExponent M * (t n - firstHitTime M (δ n) n ω))
      (meshEndpointLaw M x hr : Measure ℝ) id :=
  mesh_time_moments_of_tail M hx hδ hr hρ ht hdim (meshTimeTail_of_radial M h)

theorem mesh_time_bias_variance_of_tail (h : MeshTimeTail M) :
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
      (mesh_time_moments_of_tail M hx hδ hr hρ ht hdim h))

end ParticleReview.Shrinking
