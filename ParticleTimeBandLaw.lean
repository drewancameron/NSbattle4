module

public import ParticleBandProjectedCuts
public import ParticleTimeBandApprox
public import ParticleTimeBandDelta
import ParticleMeshHitLinear

/-! # The stopping-time law above the population mesh

At fixed step count, pass from the original row to the Gaussian projection.
Only then refine the step approximation. The normalized evidence survives
at the critical exponent, independently of the strict-cut fluctuations.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {x : Point d} {δ t : ℕ → ℝ}

private theorem time_band_replace (hδ : ∀ n, 0 < δ n)
    (X : ℕ → ∀ n, Noise M.toSamplerData n → ℝ) {a : ℕ → ℝ} {b : ℝ}
    (h : Tendsto a atTop (𝓝 b)) :
    BandNear M
      (fun m n ω => X m n ω + a n * (sqrt (population n) * (normalizedRemainder M δ n ω - M.evidence)))
      (fun m n ω => X m n ω + b * sqrt (population n) * (normalizedRemainder M δ n ω - M.evidence)) := by
  intro ε he
  obtain ⟨B,hB,hb⟩ := mesh_remainder_tight M hδ (le_refl (1/2)) he
  refine Eventually.of_forall fun m => ?_
  filter_upwards [Metric.tendsto_nhds.mp h _ (div_pos he hB)] with n hn
  rw [Real.dist_eq] at hn
  refine (measureReal_mono ?_).trans (hb n)
  intro ω hω
  simp only [mem_ofPred_eq,mul_assoc b,add_sub_add_left_eq_sub,← sub_mul,abs_mul,
    abs_of_nonneg (sqrt_nonneg _)] at hω
  rw [sqrt_eq_rpow] at hω
  exact le_of_not_gt fun hh => hω.not_gt ((mul_le_mul_of_nonneg_left hh.le
    (abs_nonneg _)).trans_lt ((lt_div_iff₀ hB).mp hn))

variable (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
  (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))

include hx hδ hd hbig ht

/-- Distributional limit for a positive peak coefficient and exponent in
(0, 1/2]. The displacement is centred at the exact deterministic crossing. -/
theorem above_time_band_law {p c : ℝ} (hp : 0 < p) (hp' : p ≤ 1/2)
    (hc : 0 < c) (hpk : MeshPeak M p c) :
    let V := rareCoefficient M x * (c^2 * timeBandStepConstant p) +
      (if p = 1/2 then 1/M.evidence else 0)^2 * lateVariance M
    TendstoInDistribution (fun n ω => timeBandScale p (r (t n)) n *
      (t n - firstHitTime M (δ n) n ω)) atTop id
      (runLaw M.toSamplerData) (gaussianReal 0 V.toNNReal) := by
  intro V
  let b := if p = 1/2 then 1/M.evidence else 0
  let u := timeBandStepLevel p
  let w := timeBandStepWeight c
  let X (m n : ℕ) (ω : Noise M.toSamplerData n) :=
    ∑ i, w m i * bandDeficit M δ t n ω (u m i * r (t n))
  have hcut m := gaussian_band_projected_cuts M hx hδ hd hbig ht (u m) (w m) b
    (fun i => Ioo_subset_Ioc_self (timeBandStepLevel_mem_Ioo hp m i))
  have hv := ((timeBandStepVariance_tendsto hp c).const_mul (rareCoefficient M x)).add_const
    (b^2 * lateVariance M)
  have hnear := (time_band_approx M hδ hd hbig ht hp hc hpk).trans
    (time_band_replace M hδ X (time_band_coeff M hδ hd ht hp'))
  refine time_band_delta M hδ hd ht _ (band_gaussian_transfer ?_ ?_ hnear
    (fun m => (hcut m).2) (fun m => (hcut m).1) hv)
  · intro n
    exact ((((measurable_firstHitTime M (δ n) n).const_sub _).exp).sub_const _).const_mul _
  · intro m n
    exact (Finset.measurable_fun_sum _ fun _ _ =>
      (bandDeficit_measurable M δ t n _).const_mul _).add
        (((measurable_normalizedRemainder M δ n).sub_const _).const_mul _)

end ParticleReview.Shrinking
