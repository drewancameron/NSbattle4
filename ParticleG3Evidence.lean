module

public import ParticleG3Completed
public import ParticleG3Stopped
import StoppedEvidenceLLN

/-! # G3. Evidence inference at the uncapped strict stop

The family score uses all events through the first strict hit, including
its replacement. Consistency in probability of the fit and the previously
proved row moments of the stopped total suffice for the variance ratio.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} (M : Model d) {δ t : ℝ}

theorem g3ReportedEvidenceVariance_consistent (hδ : 0 < δ)
    (ht : 0 < t) (heq : remainderCentre M t = δ * deadCentre M t) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω |
      ε ≤ |g3EvidenceVariance M n (stopIndex M.toSamplerData n ω δ) ω -
        evidenceAsymptoticVariance M t|}) atTop (𝓝 0) := by
  rw [← limitCov_evidence_diagonal M (scalarEvidenceTests M) ht.le,
    ← markedLimitCov_likelihood]
  exact g3StoppedCov_consistent M hδ ht heq (EvidenceBounds.likelihood M)
    (EvidenceBounds.likelihood M) ε hε

/-- Relative consistency for the actual variance of the reported estimate
at any positive tolerance, with no cap on the index. -/
theorem g3ReportedEvidenceVariance_ratio (hδ : 0 < δ) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω |
      ε ≤ |(g3EvidenceVariance M n (stopIndex M.toSamplerData n ω δ) ω / population n) /
        variance (stoppedTotal M hδ n) (runLaw M.toSamplerData n) - 1|}) atTop (𝓝 0) := by
  obtain ⟨t,ht,heq,-⟩ := exists_unique_evidenceCrossing M hδ
  have hv := limitCov_evidence_pos M (scalarEvidenceTests M) ht.le
  rw [limitCov_evidence_diagonal M _ ht.le] at hv
  simpa only [div_div] using varianceRatio_of_common_limit (runLaw M.toSamplerData)
    (fun n ω => g3EvidenceVariance M n (stopIndex M.toSamplerData n ω δ) ω) _ hv
    (reportedEvidence_bias_variance_tendsto M hδ ht heq).2
    (g3ReportedEvidenceVariance_consistent M hδ ht heq) ε hε

theorem g3ReportedEvidence_standardNormal (hδ : 0 < δ) :
    TendstoInDistribution (fun n ω => (stoppedTotal M hδ n ω - M.evidence) /
      g3EvidenceSE M n (stopIndex M.toSamplerData n ω δ) ω) atTop id (runLaw M.toSamplerData)
      (gaussianReal 0 1) := by
  obtain ⟨t,ht,heq,-⟩ := exists_unique_evidenceCrossing M hδ
  obtain ⟨_,_,_,_,_,_,_,hstop⟩ := generalJointCLT M (scalarEvidenceTests M) (t+1) (by linarith)
  obtain ⟨u,_,_,hu,_,_,hc⟩ := hstop δ hδ
  obtain rfl := hu t ht heq
  have hf := EvidenceBounds.likelihood M
  have h := studentized_gaussian_rows (limitCov_evidence_pos M (scalarEvidenceTests M) ht.le)
    (hc (by linarith)).2 (measurable_g3StoppedCov M δ hf.meas hf.meas)
    (g3StoppedCov_consistent M hδ ht heq hf hf)
  simpa only [g3EvidenceSE,g3EvidenceVariance,g3StoppedCov,div_div_eq_mul_div,
    mul_comm (Real.sqrt _)] using h

theorem g3ReportedLogEvidence_standardNormal (hδ : 0 < δ) :
    TendstoInDistribution (fun n ω => stoppedTotal M hδ n ω *
      (Real.log (stoppedTotal M hδ n ω) - Real.log M.evidence) /
      g3EvidenceSE M n (stopIndex M.toSamplerData n ω δ) ω) atTop id (runLaw M.toSamplerData)
      (gaussianReal 0 1) :=
  observed_log_pivot (Z := stoppedTotal M hδ)
    (S := fun n ω => g3EvidenceSE M n (stopIndex M.toSamplerData n ω δ) ω)
    (remainderCentre_zero M ▸ remainderCentre_pos M le_rfl) (measurable_stoppedTotal M hδ)
    (fun _ => stoppedEvidenceLLN M hδ) (g3ReportedEvidence_standardNormal M hδ)

end ParticleReview
