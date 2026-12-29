module

public import ParticleTimePilotCorrection
public import ParticleLateStopClock
import StoppingPath
import StoppingMeasurability

/-! # A fitted critical time pivot at the positive population mesh

Only the terminal live mean, the earlier pilot, assigned weights, the
normalized remainder and the G3 fit enter the correction. The parameter
being tested is the exact fluid crossing. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ} {ρ : ℝ}

set_option maxHeartbeats 650000 in
/-- At d = 4b the fitted pilot replaces the unknown fluid log mean.
As for the original G3 pivot, division by a zero fitted error gives zero. -/
theorem mesh_time_corrected_pivot (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hdim : (d:ℝ) = 4*M.b) :
    TendstoInDistribution (fun n ω =>
      let k := stopIndex M.toSamplerData n ω (δ n)
      let D := t n - firstHitTime M (δ n) n ω + log (stopMean M δ n ω) +
        timePilotCorrection M δ n ω
      normalizedRemainder M δ n ω * D / g3EvidenceSE M n k ω)
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 1) := by
  let K := fun n ω => stopIndex M.toSamplerData n ω (δ n)
  let V := fun n ω => g3EvidenceVariance M n (K n ω) ω
  let X := normalizedRemainder M δ
  let m := fun n => fluidLiveMean M (t n) M.likelihood
  let Y := fun n ω => X n ω * (sqrt (population n) *
    (log (m n) + timePilotCorrection M δ n ω)) / sqrt (V n ω)
  have hd := mesh_tolerance_zero hρ
  have hV : Tendsto (fun z => V z.1 z.2) (probabilityRows M) (𝓝 (lateVariance M)) := by
    rw [probabilityRows_iff]
    exact g3EvidenceVariance_late M (gaussian_late_stop M hδ hd)
  have hX : Tendsto (fun z => X z.1 z.2) (probabilityRows M) (𝓝 M.evidence) := by
    rw [probabilityRows_iff]
    exact (normalizedRemainder_approx M hδ hd).evidence_lln
  have hY : Tendsto (fun z => Y z.1 z.2) (probabilityRows M) (𝓝 0) := by
    have hD : 0 < (d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
    have hp : peakExponent M = 1/2 := (div_eq_iff hD.ne').mpr (by linarith)
    have hc := timePilot_correction M hδ hr hρ ht
    simp only [hp,← Real.sqrt_eq_rpow] at hc
    have h := (hX.mul hc).div hV.sqrt (sqrt_pos.mpr (lateVariance_pos M)).ne'
    rw [mul_zero,zero_div] at h
    exact h
  have hmY (n : ℕ) : Measurable (Y n) := by
    have hmV : Measurable (V n) :=
      measurable_g3TotalCov_at_index (.gaussian M) (EvidenceBounds.likelihood M).meas
        (EvidenceBounds.likelihood M).meas n (measurable_stopIndex M.toSamplerData n (δ n))
    exact ((measurable_normalizedRemainder M δ n).mul
      (((measurable_timePilotCorrection M δ n).const_add _).const_mul _)).div hmV.sqrt
  have h := continuous_comp_slutsky_rows (g := fun p : ℝ × ℝ => p.1 + p.2) (by fun_prop)
    (shrinking_time_corrected_all M hδ hd ht).2 hmY ((probabilityRows_iff M).mp hY)
  apply h.congr
  · intro n
    refine ae_of_all _ fun ω => ?_
    have hm : 0 < m n := div_pos (remainderCentre_pos M (ht n).1.le) (exp_pos _)
    dsimp only [Y,X,V,K,m]
    rw [Real.log_div (stopMean_pos M δ n ω).ne' hm.ne', g3EvidenceSE,
      div_div_eq_mul_div,div_div_eq_mul_div]
    ring
  · exact ae_of_all _ fun z => add_zero z

end ParticleReview.Shrinking
