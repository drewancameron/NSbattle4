module

public import ParticleTimeBandLaw
public import ParticleTimeBandMoment
import ParticleFineExample

/-! # Actual time moments above the population mesh

The critical dimension retains the evidence variance and an independent
peak contribution. In higher dimensions the peak term alone survives
on the finer scale √N r^(1/2-p). -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {x : Point d} {δ t : ℕ → ℝ}
  (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
  (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))

include hx hδ hd hbig ht

/-- Joint statement of the weak law and actual moment limits. The moment
transfer uses the same scale as the weak law. -/
theorem above_time_band_moments_model (hp : peakExponent M ≤ 1/2) :
    let p := peakExponent M
    let V := rareCoefficient M x * ((meshPeakCoefficient M x)^2 * timeBandStepConstant p) +
      (if p = 1/2 then 1/M.evidence else 0)^2 * lateVariance M
    let X := fun n ω => timeBandScale p (r (t n)) n * (t n - firstHitTime M (δ n) n ω)
    TendstoInDistribution X atTop id (runLaw M.toSamplerData) (gaussianReal 0 V.toNNReal) ∧
      TimeMoments (runLaw M.toSamplerData) X (gaussianReal 0 V.toNNReal) id := by
  have hw := above_time_band_law M hx hδ hd hbig ht (peakExponent_pos M) hp
    (meshPeakCoefficient_pos M x) (meshPeak_ellipsoid M hx)
  exact ⟨hw,above_time_band_transfer_model M hδ hd one_pos (hbig.eventually_ge_atTop 1)
    ht (peakExponent_pos M) hp le_rfl hw⟩

/-- At d = 4b the limiting variance includes the squared peak coefficient
times the rare coefficient divided by six. -/
theorem above_time_critical_model (hdim : (d:ℝ) = 4*M.b) :
    let V := lateVariance M / M.evidence ^ 2 +
      (meshPeakCoefficient M x) ^ 2 * rareCoefficient M x / 6
    let X := fun n ω => sqrt (population n) * (t n - firstHitTime M (δ n) n ω)
    TendstoInDistribution X atTop id (runLaw M.toSamplerData) (gaussianReal 0 V.toNNReal) ∧
      TimeMoments (runLaw M.toSamplerData) X (gaussianReal 0 V.toNNReal) id := by
  have hD : 0 < (d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
  have hp : peakExponent M = 1/2 := (div_eq_iff hD.ne').mpr (by linarith)
  have hvar : rareCoefficient M x * ((meshPeakCoefficient M x)^2 * timeBandStepConstant (1/2)) +
      (1/M.evidence)^2 * lateVariance M = lateVariance M / M.evidence ^ 2 +
        (meshPeakCoefficient M x)^2 * rareCoefficient M x / 6 := by
    unfold timeBandStepConstant
    ring
  simpa only [hp,ite_true,timeBandScale,sub_self,Real.rpow_zero,mul_one,hvar] using
    above_time_band_moments_model M hx hδ hd hbig ht hp.le

/-- For d > 4b the root-population scale is reduced by a fractional power
of the exact crossing rank. Both actual moments use that same scale. -/
theorem above_time_higher_model (hdim : 4*M.b < (d:ℝ)) :
    let p := peakExponent M
    let V := (meshPeakCoefficient M x)^2 * rareCoefficient M x *
      (2*p^2 / ((1+p)*(1+2*p)))
    let X := fun n ω => sqrt (population n) * (r (t n))^((1:ℝ)/2-p) *
      (t n - firstHitTime M (δ n) n ω)
    TendstoInDistribution X atTop id (runLaw M.toSamplerData) (gaussianReal 0 V.toNNReal) ∧
      TimeMoments (runLaw M.toSamplerData) X (gaussianReal 0 V.toNNReal) id := by
  have hp := peakExponent_lt_half M hdim
  have hvar : rareCoefficient M x * ((meshPeakCoefficient M x)^2 *
      timeBandStepConstant (peakExponent M)) = (meshPeakCoefficient M x)^2 *
        rareCoefficient M x * timeBandStepConstant (peakExponent M) := by ring
  have h := above_time_band_moments_model M hx hδ hd hbig ht hp.le
  simp only [ite_eq_right hp.ne,zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero,hvar] at h
  exact h

end ParticleReview.Shrinking
