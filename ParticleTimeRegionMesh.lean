module

public import ParticleTimeRegionWindow

/-! # A spatial test for positive mesh moments under the original assumptions

These equivalences isolate the remaining term in both dimension ranges.
The event in the integral requires more than exp(N)/2 new likelihood
records outside the prescribed region, all strictly before the hit.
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

/-- This version requires no choice of the constants in the tail estimates.
Each single window gives a necessary condition. They are jointly sufficient. -/
theorem mesh_time_remote_iff {A : Type*} [MeasurableSpace A] {Q : Measure A}
    [IsProbabilityMeasure Q] {Y : A → ℝ} {p : ℝ}
    (hp : 0 < p) (hp' : p ≤ 1/2) (hpeak : p ≤ peakExponent M)
    (hw : TendstoInDistribution (fun n ω => (population n)^p *
      (t n - firstHitTime M (δ n) n ω)) atTop Y (runLaw M.toSamplerData) Q) :
    TimeMoments (runLaw M.toSamplerData) (fun n ω => (population n)^p *
      (t n - firstHitTime M (δ n) n ω)) Q Y ↔
    ∀ a K : ℝ, 0 < a → 0 < K →
      Tendsto (fun n => ∫ ω, ((timeRemoteWindow M δ t a K n).indicator (fun w =>
        (population n)^p * (t n - firstHitTime M (δ n) n w)) ω)^2 ∂runLaw M.toSamplerData n)
          atTop (𝓝 0) := by
  constructor
  · intro h a K _ _
    obtain ⟨C,_,hfar⟩ := firstHitTime_mesh_far M hδ hr hρ
    let B n := max (timeMeshBound (meshTieCost M) C n) (timeMeshBound (meshTieCost M) K n)
    have hB : ∀ᶠ n in atTop, ∀ y : ℝ, B n ≤ y → (runLaw M.toSamplerData n).real
        {ω | y ≤ (stopIndex M.toSamplerData n ω (δ n):ℝ)} ≤ 1/y^3 := by
      filter_upwards [hfar] with n hn
      exact fun y hy => hn y ((le_max_left ..).trans hy)
    have h0 := (time_moments_iff_window M hδ (mesh_tolerance_zero hρ) ht hp hp' hpeak hB hw a).mp h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
    intro n
    have hi : MemLp (firstHitTime M (δ n) n) 2 (runLaw M.toSamplerData n) := by
      simpa using firstHitTime_memLp M (hδ n) n 2
    have hx := ((memLp_const (t n)).sub hi).const_mul ((population n)^p)
    refine integral_mono (hx.indicator (measurable_timeRemoteWindow M δ t a K n).nullMeasurableSet).integrable_sq
      (hx.indicator (measurable_timeDelayWindow M δ t a B n).nullMeasurableSet).integrable_sq ?_
    intro ω
    dsimp only
    by_cases he : ω ∈ timeRemoteWindow M δ t a K n
    · have hg : ω ∈ timeDelayWindow M δ t a B n :=
        ⟨he.1.1,he.1.2.1,he.1.2.2.trans (le_max_right ..)⟩
      rw [Set.indicator_of_mem he,Set.indicator_of_mem hg]
    rw [Set.indicator_of_notMem he,zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  · intro h
    obtain ⟨a,K,ha,hK,he⟩ := mesh_time_remote_criterion M hδ hr hρ ht hp hp' hpeak hw
    exact he.mpr (h a K ha hK)

include hx in
theorem mesh_time_moments_iff_remote (hdim : 4*M.b ≤ (d:ℝ)) :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => (population n)^peakExponent M * (t n - firstHitTime M (δ n) n ω))
      (meshEndpointLaw M x hr : Measure ℝ) id ↔
    ∀ a K : ℝ, 0 < a → 0 < K →
      Tendsto (fun n => ∫ ω, ((timeRemoteWindow M δ t a K n).indicator (fun w =>
        (population n)^peakExponent M * (t n - firstHitTime M (δ n) n w)) ω)^2
          ∂runLaw M.toSamplerData n) atTop (𝓝 0) := by
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
  have hp : peakExponent M ≤ 1/2 := (div_le_iff₀ hd).mpr (by linarith only [hdim])
  exact mesh_time_remote_iff M hδ hr hρ ht (peakExponent_pos M) hp le_rfl
    (mesh_time_law M hx hδ hr hρ ht hdim)

theorem mesh_time_gaussian_moments_iff_remote (hdim : (d:ℝ) < 4*M.b) :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => sqrt (population n) * (t n - firstHitTime M (δ n) n ω))
      (gaussianReal 0 (lateVariance M / M.evidence^2).toNNReal) id ↔
    ∀ a K : ℝ, 0 < a → 0 < K →
      Tendsto (fun n => ∫ ω, ((timeRemoteWindow M δ t a K n).indicator (fun w =>
        sqrt (population n) * (t n - firstHitTime M (δ n) n w)) ω)^2
          ∂runLaw M.toSamplerData n) atTop (𝓝 0) := by
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
  have hp : 1/2 ≤ peakExponent M := (le_div_iff₀ hd).mpr (by linarith only [hdim])
  simp only [sqrt_eq_rpow]
  exact mesh_time_remote_iff M hδ hr hρ ht (by norm_num) le_rfl hp
    (by simpa only [sqrt_eq_rpow] using shrinking_time_raw M hdim hδ (mesh_tolerance_zero hρ) ht)

end ParticleReview.Shrinking
