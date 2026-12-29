module

public import ParticleTimeMomentBound
public import ParticleLateStopCriterion
public import ParticleModerateEndpoint
public import ParticleOccupancyStopTimeLaw
import InitialObservationCLT

/-! # Actual moments of the Gaussian and vanishing time fluctuations

The logarithm tail is the only extra input. The corrected clock works
in all dimensions. Below the critical dimension the original time has
the same moments on the root-population scale after dividing out the
evidence. Above that dimension the population-power error vanishes in
quadratic mean on either side of the mesh.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Real NestedSampling
open scoped NNReal
namespace ParticleReview.Shrinking

private theorem time_gaussian_scale {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : ∀ n, Ω n → ℝ} {a t : ℕ → ℝ} {v : ℝ≥0}
    (h : TimeMoments P (fun n ω => a n * (t n - X n ω)) (gaussianReal 0 v) id)
    (ha : ∀ n, 0 < a n) :
    (∀ᶠ n in atTop, MemLp (X n) 2 (P n)) ∧
    Tendsto (fun n => a n * (t n - ∫ ω, X n ω ∂P n)) atTop (𝓝 0) ∧
    Tendsto (fun n => (a n)^2 * ∫ ω, (t n - X n ω)^2 ∂P n) atTop (𝓝 (v : ℝ)) ∧
    Tendsto (fun n => (a n)^2 * variance (X n) (P n)) atTop (𝓝 (v : ℝ)) := by
  obtain ⟨hi,hz,hm,hs,hv⟩ := h.scale ha
  have hq : (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v) = v := by
    simpa only [Pi.pow_apply,id_eq,integral_id_gaussianReal,show (0:ℝ)^2 = 0 by norm_num,
      sub_zero] using (variance_eq_sub hz).symm.trans variance_id_gaussianReal
  simp only [id_eq,integral_id_gaussianReal,hq,variance_id_gaussianReal] at hm hs hv
  exact ⟨hi,hm,hs,hv⟩

variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ}
  (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
  (hl : CubicTail (runLaw M.toSamplerData) (fun n ω =>
    sqrt (population n) * |log (normalizedRemainder M δ n ω) - log M.evidence|))

include hδ hd ht hl

/-- Exact correction by the physical live mean, in all dimensions. -/
theorem time_corrected_of_log :
    let D := fun n ω => t n - firstHitTime M (δ n) n ω +
      log (stopMean M δ n ω / fluidLiveMean M (t n) M.likelihood)
    TimeMoments (runLaw M.toSamplerData) (fun n ω => sqrt (population n) * M.evidence * D n ω)
      (gaussianReal 0 (lateVariance M).toNNReal) id := by
  intro D
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  obtain ⟨C,_,hc⟩ := hl.const_mul hz
  refine time_moments_of_tail (shrinking_time_corrected_all M hδ hd ht).1 (C := C) ?_
  filter_upwards [hc] with n hn
  intro y hy
  refine (measureReal_mono ?_).trans (hn y hy)
  intro ω hω
  have he : D n ω = log (normalizedRemainder M δ n ω) - log M.evidence :=
    (log_weight_time M hδ ht n ω (stopMean_pos M δ n ω)).symm
  change y ≤ |sqrt (population n) * M.evidence * D n ω| at hω
  rw [he,abs_mul,abs_mul,abs_of_pos hz,abs_of_nonneg (sqrt_nonneg _),mul_comm _ M.evidence,
    mul_assoc] at hω
  exact hω

/-- At any positive shrinking tolerance below dimension 4b the moments
converge under the original row laws at the exact crossing. -/
theorem time_subcritical_of_log (hdim : (d:ℝ) < 4*M.b) :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => sqrt (population n) * (t n - firstHitTime M (δ n) n ω))
      (gaussianReal 0 (lateVariance M / M.evidence^2).toNNReal) id := by
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
  have hp : 1/2 ≤ peakExponent M := (le_div_iff₀ hd').mpr (by linarith only [hdim])
  have hb := time_tail_of_log M hδ hd ht (time_scale_le (p := 1/2) le_rfl)
    (time_fluidGap_tail M hδ hd ht (by norm_num) le_rfl hp) hl
  simp only [← sqrt_eq_rpow] at hb
  obtain ⟨_,_,hb⟩ := hb
  exact time_moments_of_tail (shrinking_time_raw M hdim hδ hd ht) hb

/-- In high dimensions the population-power error has a point mass
limit on both sides of the mesh. -/
theorem time_vanish_of_log (hdim : 4*M.b < (d:ℝ))
    (hside : Tendsto (fun n => population n * δ n) atTop atTop ∨
      Tendsto (fun n => population n * δ n) atTop (𝓝 0)) :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => (population n)^(peakExponent M) * (t n - firstHitTime M (δ n) n ω))
      (gaussianReal 0 0) id := by
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
  have hp : peakExponent M ≤ 1/2 := (div_le_iff₀ hd').mpr (by linarith only [hdim])
  obtain ⟨_,_,hb⟩ := time_tail_of_log M hδ hd ht (time_scale_le hp)
    (time_fluidGap_tail M hδ hd ht (peakExponent_pos M) hp le_rfl) hl
  have h0 : TendstoInDistribution (fun _ _ => (0:ℝ)) atTop id
      (runLaw M.toSamplerData) (gaussianReal 0 0) := by
    apply (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      (fun _ => aemeasurable_const) aemeasurable_id).mpr
    intro f
    simp [gaussianReal_zero_var]
  refine time_moments_of_tail (tendstoInDistribution_of_row_perturbation h0
    (fun n => ((measurable_firstHitTime M (δ n) n).const_sub _).const_mul _)
    (fun _ => measurable_const) ?_) hb
  intro ε hε
  have hn n : 0 ≤ (population n)^(peakExponent M) := by unfold population; positivity
  simp only [sub_zero,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hn _)]
  rcases hside with h|h
  · exact shrinking_time_endpoint_vanish M hdim hδ hd ht h ε hε
  · exact submesh_time_vanish M hδ h ht hdim ε hε

/-- Center the corrected time at the same crossing as the raw time. -/
theorem time_corrected_scale_of_log :
    let X := fun n ω => firstHitTime M (δ n) n ω -
      log (stopMean M δ n ω / fluidLiveMean M (t n) M.likelihood)
    (∀ᶠ n in atTop, MemLp (X n) 2 (runLaw M.toSamplerData n)) ∧
    Tendsto (fun n => sqrt (population n) * M.evidence *
      (t n - ∫ ω, X n ω ∂runLaw M.toSamplerData n)) atTop (𝓝 0) ∧
    Tendsto (fun n => population n * M.evidence^2 *
      ∫ ω, (t n - X n ω)^2 ∂runLaw M.toSamplerData n) atTop (𝓝 (lateVariance M)) ∧
    Tendsto (fun n => population n * M.evidence^2 *
      variance (X n) (runLaw M.toSamplerData n)) atTop (𝓝 (lateVariance M)) := by
  intro X
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  have hn n : 0 < population n := by unfold population; positivity
  have h : TimeMoments (runLaw M.toSamplerData)
      (fun n ω => sqrt (population n) * M.evidence * (t n - X n ω))
      (gaussianReal 0 (lateVariance M).toNNReal) id := by
    have he n ω : t n - X n ω = t n - firstHitTime M (δ n) n ω +
        log (stopMean M δ n ω / fluidLiveMean M (t n) M.likelihood) := by
      unfold X
      ring
    simp_rw [he]
    exact time_corrected_of_log M hδ hd ht hl
  simpa only [mul_pow,Real.sq_sqrt (hn _).le,Real.coe_toNNReal _ (lateVariance_pos M).le] using
    time_gaussian_scale h (fun n => mul_pos (sqrt_pos.mpr (hn n)) hz)

/-- Actual physical bias, mean square error and variance below dimension 4b. -/
theorem time_subcritical_scale_of_log (hdim : (d:ℝ) < 4*M.b) :
    let X := fun n => firstHitTime M (δ n) n
    let V := lateVariance M / M.evidence^2
    (∀ᶠ n in atTop, MemLp (X n) 2 (runLaw M.toSamplerData n)) ∧
    Tendsto (fun n => sqrt (population n) *
      (t n - ∫ ω, X n ω ∂runLaw M.toSamplerData n)) atTop (𝓝 0) ∧
    Tendsto (fun n => population n *
      ∫ ω, (t n - X n ω)^2 ∂runLaw M.toSamplerData n) atTop (𝓝 V) ∧
    Tendsto (fun n => population n *
      variance (X n) (runLaw M.toSamplerData n)) atTop (𝓝 V) := by
  have hn n : 0 < population n := by unfold population; positivity
  have hv := div_nonneg (lateVariance_pos M).le (sq_nonneg M.evidence)
  simpa only [Real.sq_sqrt (hn _).le,Real.coe_toNNReal _ hv] using
    time_gaussian_scale (time_subcritical_of_log M hδ hd ht hl hdim)
      (fun n => sqrt_pos.mpr (hn n))

/-- Both the actual variance and the squared error about the exact
fluid crossing vanish at the mesh scaling away from the mesh. -/
theorem time_vanish_scale_of_log (hdim : 4*M.b < (d:ℝ))
    (hside : Tendsto (fun n => population n * δ n) atTop atTop ∨
      Tendsto (fun n => population n * δ n) atTop (𝓝 0)) :
    let X := fun n => firstHitTime M (δ n) n
    let a := fun n => (population n)^(peakExponent M)
    (∀ᶠ n in atTop, MemLp (X n) 2 (runLaw M.toSamplerData n)) ∧
    Tendsto (fun n => a n * (t n - ∫ ω, X n ω ∂runLaw M.toSamplerData n)) atTop (𝓝 0) ∧
    Tendsto (fun n => (a n)^2 *
      ∫ ω, (t n - X n ω)^2 ∂runLaw M.toSamplerData n) atTop (𝓝 0) ∧
    Tendsto (fun n => (a n)^2 * variance (X n) (runLaw M.toSamplerData n)) atTop (𝓝 0) := by
  simpa only [NNReal.coe_zero] using
    time_gaussian_scale (time_vanish_of_log M hδ hd ht hl hdim hside)
      (fun _ => by unfold population; positivity)

end ParticleReview.Shrinking
