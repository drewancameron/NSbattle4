module

public import ParticleLateStopClock
public import StoppedPathDelta
import Mathlib.Analysis.Calculus.DSlope

/-! # Joint log transfer for the normalized remainder at the strict stop

A companion statistic converging jointly with the evidence-scale fluctuation
of the normalized remainder keeps the same joint limit when the second
coordinate is replaced by the log fluctuation multiplied by the true
evidence. The companion is arbitrary. No independence or product structure
of the limit is used.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ : ℕ → ℝ}

/-- Joint delta method for the logarithm at the evidence. The companion
coordinate takes values in any separable normed space and is left unchanged.
The hypothesis `hc` is consistency of `Y` for the evidence in probability. -/
theorem log_joint_of_lln {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {X : ∀ n, Noise M.toSamplerData n → E} {Y : ∀ n, Noise M.toSamplerData n → ℝ}
    (hX : ∀ n, Measurable (X n)) (hm : ∀ n, Measurable (Y n))
    (hc : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |Y n ω - M.evidence|}) atTop (𝓝 0))
    {ν : Measure (E × ℝ)} [IsProbabilityMeasure ν]
    (h : TendstoInDistribution
      (fun n ω => (X n ω, Real.sqrt (population n) * (Y n ω - M.evidence)))
      atTop id (runLaw M.toSamplerData) ν) :
    TendstoInDistribution
      (fun n ω => (X n ω, Real.sqrt (population n) * M.evidence *
        (Real.log (Y n ω) - Real.log M.evidence)))
      atTop id (runLaw M.toSamplerData) ν := by
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  let g := dslope Real.log M.evidence
  have hg : ContinuousAt g M.evidence :=
    continuousAt_dslope_same.mpr (Real.differentiableAt_log hz.ne')
  have hp := prodMk_real_slutsky_rows (c := g M.evidence) h
    (fun n => (hX n).prodMk (((hm n).sub_const _).const_mul _))
    (fun n => (measurable_logSlope M.evidence).comp (hm n)) (by
      intro ε hε
      obtain ⟨b,hb,hd⟩ := Metric.continuousAt_iff.mp hg ε hε
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hc b hb)
        (fun _ => bot_le)
      intro n
      apply measure_mono
      intro ω hω
      change ε ≤ |g (Y n ω) - g M.evidence| at hω
      change b ≤ |Y n ω - M.evidence|
      contrapose! hω
      rw [← Real.dist_eq]
      exact hd (by rwa [Real.dist_eq]))
  have hs := hp.continuous_comp
    (g := fun p : (E × ℝ) × ℝ => (p.1.1, p.1.2 * (M.evidence * p.2))) (by fun_prop)
  apply hs.congr
  · intro n
    apply ae_of_all
    intro ω
    simp only [Function.comp_apply]
    rw [← sub_smul_dslope Real.log M.evidence (Y n ω),smul_eq_mul]
    congr 1
    ring
  · apply ae_of_all
    intro p
    have hv : g M.evidence = M.evidence⁻¹ := by simp [g,Real.deriv_log]
    simp only [Function.comp_apply,id_eq,hv]
    rw [mul_inv_cancel₀ hz.ne',mul_one]

/-- At the first strict stop for any positive tolerances tending to zero, a
measurable real companion converging jointly with the evidence-scale
fluctuation of the normalized remainder has the same joint limit with the
log fluctuation multiplied by the true evidence. -/
theorem fine_log_joint (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    {X : ∀ n, Noise M.toSamplerData n → ℝ} (hX : ∀ n, Measurable (X n))
    {ν : Measure (ℝ × ℝ)} [IsProbabilityMeasure ν]
    (h : TendstoInDistribution
      (fun n ω => (X n ω, Real.sqrt (population n) *
        (normalizedRemainder M δ n ω - M.evidence)))
      atTop id (runLaw M.toSamplerData) ν) :
    TendstoInDistribution
      (fun n ω => (X n ω, Real.sqrt (population n) * M.evidence *
        (Real.log (normalizedRemainder M δ n ω) - Real.log M.evidence)))
      atTop id (runLaw M.toSamplerData) ν :=
  have ha := normalizedRemainder_approx M hδ hd
  log_joint_of_lln M hX ha.1 ha.evidence_lln h

end ParticleReview.Shrinking
