module

public import ParticleTimeTravelAboveDelay
public import ParticleModerateEndpoint
import InitialObservationCLT

/-! # Moment transfer at shrinking tolerances above one positive mesh

An eventual positive lower bound for Nδ suffices. Only the reference
tolerance ρ/N needs the spatial travel estimate. We identify the
Gaussian moments below the critical dimension, and vanishing moments
on the population-power scale strictly above that dimension when
Nδ tends to infinity.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ} {ρ : ℝ}

/-- The remote upper cutoff can be chosen at the lower mesh. -/
theorem above_time_far (hr : 0 < ρ) (hlow : ∀ᶠ n in atTop, ρ ≤ population n * δ n) :
    ∃ B : ℕ → ℝ, ∀ᶠ n in atTop, ∀ y : ℝ, B n ≤ y → (runLaw M.toSamplerData n).real
      {ω | y ≤ (stopIndex M.toSamplerData n ω (δ n):ℝ)} ≤ 1/y^3 := by
  have hn (n : ℕ) : 0 < population n := by unfold population; positivity
  obtain ⟨K,_,hfar⟩ := firstHitTime_mesh_far M (δ := fun n => ρ / population n)
    (fun n => div_pos hr (hn n)) hr
    (tendsto_const_nhds.congr fun n => (mul_div_cancel₀ ρ (hn n).ne').symm)
  let B := timeMeshBound (meshTieCost M) K
  have hB : ∀ᶠ n in atTop, ∀ y : ℝ, B n ≤ y → (runLaw M.toSamplerData n).real
      {ω | y ≤ (stopIndex M.toSamplerData n ω (δ n):ℝ)} ≤ 1/y^3 := by
    filter_upwards [hfar,hlow] with n hf hl
    intro y hy
    refine (measureReal_mono ?_).trans (hf y hy)
    intro ω hω
    change y ≤ (stopIndex M.toSamplerData n ω (δ n):ℝ) at hω
    change y ≤ (stopIndex M.toSamplerData n ω (ρ / population n):ℝ)
    exact le_trans hω (Nat.cast_le.mpr (stopIndex_antitone M n ω
      (div_pos hr (hn n)) ((div_le_iff₀' (hn n)).mpr hl)))
  exact ⟨B,hB⟩

/-- Every available weak law at one of the admissible powers transfers
to the first two moments, including the actual variance. -/
theorem above_time_transfer_of_travel (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hr : 0 < ρ) (hlow : ∀ᶠ n in atTop, ρ ≤ population n * δ n)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    {A : Type*} [MeasurableSpace A] {Q : Measure A} [IsProbabilityMeasure Q]
    {Y : A → ℝ} {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1/2) (hpeak : p ≤ peakExponent M)
    (hw : TendstoInDistribution (fun n ω => (population n)^p *
      (t n - firstHitTime M (δ n) n ω)) atTop Y (runLaw M.toSamplerData) Q)
    (h : MeshTravelBound M (fun n => ρ / population n)) :
    TimeMoments (runLaw M.toSamplerData) (fun n ω => (population n)^p *
      (t n - firstHitTime M (δ n) n ω)) Q Y := by
  obtain ⟨B,hB⟩ := above_time_far M hr hlow
  exact (time_moments_iff_window M hδ hd ht hp hp' hpeak hB hw 1).mpr
    (above_time_window_of_travel M hδ hr hlow (fun n => (ht n).1) (le_min hp' hpeak) h B)

/-- Gaussian moments for every shrinking tolerance with Nδ bounded
away from zero, below dimension 4b. -/
theorem above_time_gaussian_moments_of_travel (hδ : ∀ n, 0 < δ n)
    (hd : Tendsto δ atTop (𝓝 0)) (hr : 0 < ρ)
    (hlow : ∀ᶠ n in atTop, ρ ≤ population n * δ n)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hdim : (d:ℝ) < 4*M.b) (h : MeshTravelBound M (fun n => ρ / population n)) :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => sqrt (population n) * (t n - firstHitTime M (δ n) n ω))
      (gaussianReal 0 (lateVariance M / M.evidence^2).toNNReal) id := by
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
  have hp : 1/2 ≤ peakExponent M := (le_div_iff₀ hd').mpr (by linarith only [hdim])
  simp only [sqrt_eq_rpow]
  exact above_time_transfer_of_travel M hδ hd hr hlow ht (by norm_num) le_rfl hp
    (by simpa only [sqrt_eq_rpow] using shrinking_time_raw M hdim hδ hd ht) h

/-- When Nδ tends to infinity in dimension strictly above 4b, both
moments vanish on the population-power scale. -/
theorem above_time_vanish_of_travel (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hr : 0 < ρ)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hdim : 4*M.b < (d:ℝ)) (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
    (h : MeshTravelBound M (fun n => ρ / population n)) :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => (population n)^(peakExponent M) * (t n - firstHitTime M (δ n) n ω))
      (gaussianReal 0 0) id := by
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
  have hp : peakExponent M ≤ 1/2 := (div_le_iff₀ hd').mpr (by linarith only [hdim])
  refine above_time_transfer_of_travel M hδ hd hr (hbig.eventually_ge_atTop ρ) ht
    (peakExponent_pos M) hp le_rfl ?_ h
  have h0 : TendstoInDistribution (fun _ _ => (0:ℝ)) atTop id
      (runLaw M.toSamplerData) (gaussianReal 0 0) := by
    apply (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      (fun _ => aemeasurable_const) aemeasurable_id).mpr
    intro f
    simp [gaussianReal_zero_var]
  refine tendstoInDistribution_of_row_perturbation h0
    (fun n => ((measurable_firstHitTime M (δ n) n).const_sub _).const_mul _)
    (fun _ => measurable_const) ?_
  intro ε hε
  have hn n : 0 ≤ (population n)^(peakExponent M) := by unfold population; positivity
  simp only [sub_zero,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hn _)]
  exact shrinking_time_endpoint_vanish M hdim hδ hd ht hbig ε hε

end ParticleReview.Shrinking
