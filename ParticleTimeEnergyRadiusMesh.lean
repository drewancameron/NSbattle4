module

public import ParticleTimeEnergyRadius
public import ParticleTimeRegionMesh

/-! # A criterion comparing remote delays to the largest starting radius

For every fixed exponential factor, only delays exceeding that factor
times one plus the largest initial radius need to be tested. The
criterion retains the strict uncapped hit and the remote records on
the original row.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Real Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ} {x : Point d} {ρ : ℝ}

/-- The remote window with a lower bound relative to all initial radii. -/
def timeRadiusWindow (δ t : ℕ → ℝ) (p a C b : ℝ) (n : ℕ) : Set (Noise M.toSamplerData n) :=
  timeRemoteWindow M δ t a C n ∩ {ω |
    exp (b * population n) * (1 + timeEnergyMax M (fun x => ‖x‖) n ω 0) <
      |(population n)^p * (t n - firstHitTime M (δ n) n ω)|}

theorem measurable_timeRadiusWindow (δ t : ℕ → ℝ) (p a C b : ℝ) (n : ℕ) :
    MeasurableSet (timeRadiusWindow M δ t p a C b n) := by
  have hy := (measurable_timeEnergyMax M (E := fun x => ‖x‖) measurable_norm n 0).mono
    ((completedFiltration M.toSamplerData n).le 0) le_rfl
  exact (measurable_timeRemoteWindow M δ t a C n).inter (measurableSet_lt
    ((hy.const_add _).const_mul _)
    (continuous_abs.measurable.comp (((measurable_firstHitTime M (δ n) n).const_sub _).const_mul _)))

/-- For any fixed factor the restriction costs a vanishing second
moment. This equivalence does not require a positive mesh ratio. -/
theorem time_radius_window_iff (hδ : ∀ n, 0 < δ n) (t : ℕ → ℝ) (p a C b : ℝ) :
    Tendsto (fun n => ∫ ω, ((timeRemoteWindow M δ t a C n).indicator (fun w =>
      (population n)^p * (t n - firstHitTime M (δ n) n w)) ω)^2 ∂runLaw M.toSamplerData n)
        atTop (𝓝 0) ↔
    Tendsto (fun n => ∫ ω, ((timeRadiusWindow M δ t p a C b n).indicator (fun w =>
      (population n)^p * (t n - firstHitTime M (δ n) n w)) ω)^2 ∂runLaw M.toSamplerData n)
        atTop (𝓝 0) := by
  let X := fun n ω => (population n)^p * (t n - firstHitTime M (δ n) n ω)
  let R := fun n ω => exp (b * population n) * (1 + timeEnergyMax M (fun x => ‖x‖) n ω 0)
  let W := timeRemoteWindow M δ t a C
  let U := timeRadiusWindow M δ t p a C b
  let L := fun n => W n ∩ {ω | |X n ω| ≤ R n ω}
  let J := fun n (S : Set (Noise M.toSamplerData n)) =>
    ∫ ω, (S.indicator (X n) ω)^2 ∂runLaw M.toSamplerData n
  have hs (n) : J n (W n) = J n (L n) + J n (U n) := by
    have hi : MemLp (firstHitTime M (δ n) n) 2 (runLaw M.toSamplerData n) := by
      simpa using firstHitTime_memLp M (hδ n) n 2
    have hx : MemLp (X n) 2 (runLaw M.toSamplerData n) := ((memLp_const (t n)).sub hi).const_mul _
    have hu : MeasurableSet (U n) := measurable_timeRadiusWindow M δ t p a C b n
    have hl : MeasurableSet (L n) := by
      have he : L n = W n \ U n := by
        change W n ∩ {ω | |X n ω| ≤ R n ω} = W n \ (W n ∩ {ω | R n ω < |X n ω|})
        ext ω
        by_cases h : ω ∈ W n <;> simp [h]
      rw [he]
      exact (measurable_timeRemoteWindow M δ t a C n).diff hu
    unfold J
    rw [← integral_add (hx.indicator hl.nullMeasurableSet).integrable_sq
      (hx.indicator hu.nullMeasurableSet).integrable_sq]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    change _ = (((W n ∩ {ω | |X n ω| ≤ R n ω}).indicator (X n)) ω)^2 +
      (((W n ∩ {ω | R n ω < |X n ω|}).indicator (X n)) ω)^2
    by_cases h : |X n ω| ≤ R n ω
    · by_cases hw : ω ∈ W n <;> simp [h,hw,h.not_gt]
    · by_cases hw : ω ∈ W n <;> simp [h,hw,lt_of_not_ge h]
  have hL : Tendsto (fun n => J n (L n)) atTop (𝓝 0) :=
    time_energy_radius_vanish M hδ t p a C b
  change Tendsto (fun n => J n (W n)) atTop (𝓝 0) ↔ Tendsto (fun n => J n (U n)) atTop (𝓝 0)
  constructor
  · intro hW
    have h := hW.sub hL
    rw [sub_zero] at h
    exact h.congr' (Eventually.of_forall fun n => by rw [hs,add_sub_cancel_left])
  · intro hU
    have h := hL.add hU
    rw [add_zero] at h
    exact h.congr' (Eventually.of_forall fun n => (hs n).symm)

variable (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
  (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ))
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
include hδ hr hρ ht

/-- Under the original model, each test is necessary. Jointly they
suffice for transfer of the first two moments of a weak limit. -/
theorem mesh_time_radius_iff {A : Type*} [MeasurableSpace A] {Q : Measure A}
    [IsProbabilityMeasure Q] {Y : A → ℝ} {p : ℝ}
    (hp : 0 < p) (hp' : p ≤ 1/2) (hpeak : p ≤ peakExponent M)
    (hw : TendstoInDistribution (fun n ω => (population n)^p *
      (t n - firstHitTime M (δ n) n ω)) atTop Y (runLaw M.toSamplerData) Q) :
    TimeMoments (runLaw M.toSamplerData) (fun n ω => (population n)^p *
      (t n - firstHitTime M (δ n) n ω)) Q Y ↔
    ∀ a C b : ℝ, 0 < a → 0 < C → 0 < b →
      Tendsto (fun n => ∫ ω, ((timeRadiusWindow M δ t p a C b n).indicator (fun w =>
        (population n)^p * (t n - firstHitTime M (δ n) n w)) ω)^2 ∂runLaw M.toSamplerData n)
          atTop (𝓝 0) := by
  rw [mesh_time_remote_iff M hδ hr hρ ht hp hp' hpeak hw]
  exact ⟨fun h a C b ha hC _ => (time_radius_window_iff M hδ t p a C b).mp (h a C ha hC),
    fun h a C ha hC => (time_radius_window_iff M hδ t p a C 1).mpr (h a C 1 ha hC one_pos)⟩

include hx in
theorem mesh_time_moments_iff_radius (hdim : 4*M.b ≤ (d:ℝ)) :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => (population n)^peakExponent M * (t n - firstHitTime M (δ n) n ω))
      (meshEndpointLaw M x hr : Measure ℝ) id ↔
    ∀ a C b : ℝ, 0 < a → 0 < C → 0 < b →
      Tendsto (fun n => ∫ ω, ((timeRadiusWindow M δ t (peakExponent M) a C b n).indicator (fun w =>
        (population n)^peakExponent M * (t n - firstHitTime M (δ n) n w)) ω)^2
          ∂runLaw M.toSamplerData n) atTop (𝓝 0) := by
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
  have hp : peakExponent M ≤ 1/2 := (div_le_iff₀ hd).mpr (by linarith only [hdim])
  exact mesh_time_radius_iff M hδ hr hρ ht (peakExponent_pos M) hp le_rfl
    (mesh_time_law M hx hδ hr hρ ht hdim)

theorem mesh_time_gaussian_moments_iff_radius (hdim : (d:ℝ) < 4*M.b) :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => sqrt (population n) * (t n - firstHitTime M (δ n) n ω))
      (gaussianReal 0 (lateVariance M / M.evidence^2).toNNReal) id ↔
    ∀ a C b : ℝ, 0 < a → 0 < C → 0 < b →
      Tendsto (fun n => ∫ ω, ((timeRadiusWindow M δ t (1/2) a C b n).indicator (fun w =>
        sqrt (population n) * (t n - firstHitTime M (δ n) n w)) ω)^2
          ∂runLaw M.toSamplerData n) atTop (𝓝 0) := by
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
  have hp : 1/2 ≤ peakExponent M := (le_div_iff₀ hd).mpr (by linarith only [hdim])
  simp only [sqrt_eq_rpow]
  exact mesh_time_radius_iff M hδ hr hρ ht (by norm_num) le_rfl hp
    (by simpa only [sqrt_eq_rpow] using shrinking_time_raw M hdim hδ (mesh_tolerance_zero hρ) ht)

end ParticleReview.Shrinking
