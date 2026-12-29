module

public import ParticleBandPhase
public import ParticleBandJoint

/-! # Joint limit of proportional strict cuts and corrected evidence

Each finite projection uses a single Gaussian sampler row at the first
strict hit. The covariance of the cuts is the minimum kernel times the
rare coefficient. The evidence adds its own variance without cross terms.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {x : Point d} {δ t : ℕ → ℝ}
  (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
  (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))

include hx hδ hd hbig ht

/-- Repeated and unordered cuts, signed weights and zero variance are allowed. -/
theorem gaussian_band_projected_cuts {m : ℕ} (u w : Fin m → ℝ) (b : ℝ)
    (hu : ∀ i, u i ∈ Ioc (0:ℝ) 1) :
    let V := rareCoefficient M x * (∑ i, ∑ j, w i * w j * min (u i) (u j)) +
      b^2 * lateVariance M
    0 ≤ V ∧ TendstoInDistribution (fun n ω =>
      (∑ i, w i * bandDeficit M δ t n ω (u i * r (t n))) +
      b * sqrt (population n) * (normalizedRemainder M δ n ω - M.evidence))
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 V.toNNReal) := by
  intro V
  have hp J := band_projected_prefix M u w hx J hu (fun n => show 0 < r (t n) from exp_pos _)
    (band_rank_zero M hδ hd ht) (band_rank_large M hδ hd hbig ht) b
  have hv := ((band_variance_limit M x).mul_const (bandProjectedVar u w)).add
    ((scheduledTotalVariance_tendsto M).const_mul (b^2))
  have hn := BandNear.sum Finset.univ (fun i =>
    (band_proportional_source M hx hδ hd hbig ht (hu i)).const_mul (w i))
  simp only [mul_assoc b]
  refine ⟨ge_of_tendsto' hv (fun J => (hp J).1),
    band_gaussian_transfer ?_ ?_ (hn.add ((band_evidence_near M hδ hd).const_mul b))
      (fun J => (hp J).2) (fun J => (hp J).1) hv⟩
  · intro n
    exact (Finset.measurable_fun_sum _ fun _ _ =>
      (bandDeficit_measurable M δ t n _).const_mul _).add
      ((((measurable_normalizedRemainder M δ n).sub_const _).const_mul _).const_mul _)
  · intro J n
    exact (bandProjectedSource_measurable M x u w (r (t n)) J n).add
      ((((measurable_totalAt (.gaussian M) J M.toSamplerData.likelihood_measurable n).sub_const
        _).const_mul _).const_mul _)

/-- The two-cut test includes both marginal and increment distributions.
The shared covariance is half the rare coefficient. -/
theorem gaussian_band_half_joint (a c b : ℝ) :
    let V := rareCoefficient M x * (a^2 / 2 + a*c + c^2) + b^2 * lateVariance M
    0 ≤ V ∧ TendstoInDistribution (fun n ω =>
      a * bandDeficit M δ t n ω (r (t n) / 2) + c * bandDeficit M δ t n ω (r (t n)) +
      b * sqrt (population n) * (normalizedRemainder M δ n ω - M.evidence))
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 V.toNNReal) := by
  have h := gaussian_band_projected_cuts M hx hδ hd hbig ht ![1/2,1] ![a,c] b
    (by intro i; fin_cases i <;> norm_num [Set.mem_Ioc])
  norm_num [Fin.sum_univ_two, min_def] at h
  simp only [one_div,inv_mul_eq_div,← div_eq_mul_inv] at h
  dsimp only
  rw [← show a * a / 2 + a * c / 2 + (c * a / 2 + c * c) = a^2 / 2 + a*c + c^2 by ring]
  exact h

end ParticleReview.Shrinking
