module

public import ParticleG3Covariance
public import ParticleFamilyTransfer
public import EvidenceInference
import all EvidenceReportedMomentBound
import StoppedEvidenceLLN

/-! # G3. Evidence from the completed Gaussian run

The diagonal is the variance fit for the root-population fluctuation.
The standard error uses the physical population, including extinct families.
At zero fit the quotient defining each pivot evaluates to zero.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} (M : Model d) {H : ℝ}

/-- Likelihood diagonal of the centred family Gram matrix after k events. -/
def g3EvidenceVariance (n k : ℕ) (ω : Noise M.toSamplerData n) :=
  (∑ a, totalScore (.gaussian M) n k a ω M.likelihood *
    totalScore (.gaussian M) n k a ω M.likelihood) / population n

def g3EvidenceSE (n k : ℕ) (ω : Noise M.toSamplerData n) :=
  Real.sqrt (g3EvidenceVariance M n k ω) / Real.sqrt (population n)

theorem g3EvidenceVariance_nonneg (n k : ℕ) (ω : Noise M.toSamplerData n) :
    0 ≤ g3EvidenceVariance M n k ω :=
  div_nonneg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (by unfold population; positivity)

theorem measurable_g3EvidenceVariance (n k : ℕ) :
    Measurable (g3EvidenceVariance M n k) := by
  have h := measurable_g3Score (.gaussian M) .total (EvidenceBounds.likelihood M).meas n k
  exact (Finset.measurable_fun_sum _ fun a _ => (h a).mul (h a)).div_const _

/-- Any cut or completed-total pair at the initial cloud gives the empirical
covariance of its two marks with divisor N. -/
theorem g3Gram_zero {M : Model d} (S : RefreshSchedule M) (i j : G3Kind)
    (f g : Point d → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    g3Gram (g3Score S i f) (g3Score S j g) n ω 0 0 =
      testCov (S.liveMean n ω 0) f g := by
  have hz (q : G3Kind) (v : Point d → ℝ) (a : Label n) :
      g3Score S q v n (completed n 0) a ω = v (ω.1 a) - S.liveMean n ω 0 v := by
    cases q <;> simp [completed,g3Score,cutScore_zero,totalScore_zero]
  simp only [g3Gram,hz,sub_mul,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,
    ← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Label,Fintype.card_fin,
    testCov,RefreshSchedule.liveMean,RefreshSchedule.live,population]
  push_cast
  field_simp
  ring

theorem g3EvidenceVariance_zero (n : ℕ) (ω : Noise M.toSamplerData n) :
    g3EvidenceVariance M n 0 ω = initialEvidenceVariance M n ω := by
  have h := g3Gram_zero (.gaussian M) .total .total M.likelihood M.likelihood n ω
  simp only [g3Gram,g3Score,completed,mul_zero,Nat.floor_zero,testCov] at h
  rw [initialEvidenceVariance,sq]
  exact h

theorem g3CompletedEvidenceVariance_rowL2 (hH : 0 ≤ H) :
    RowL2 M (fun n ω => g3EvidenceVariance M n (completed n H) ω -
      evidenceAsymptoticVariance M H) := by
  let S := RefreshSchedule.gaussian M
  have hf := EvidenceBounds.likelihood M
  have hp := g3Covariance_pair S (RefreshSchedule.gaussian_reversible M) hH .total .total
    hf.meas hf.meas hf.bound.choose_spec hf.bound.choose_spec
  have he : evidenceAsymptoticVariance M H =
      g3Target S .total M.likelihood .total M.likelihood H H := by
    rw [← limitCov_evidence_diagonal M (scalarEvidenceTests M) hH,
      ← markedLimitCov_likelihood,← g3Gaussian_target M hH hH hf hf]
    rfl
  rw [he]
  apply hp.rowL2.of_dom
  · exact fun n => ((measurable_g3EvidenceVariance M n _).sub_const _).aestronglyMeasurable
  · exact fun n ω => le_ciSup (hp.1 n ω) (⟨H,hH,le_rfl⟩,⟨H,hH,le_rfl⟩)

private theorem scaled_completed_variance (hH : 0 ≤ H) :
    Tendsto (fun n => population n *
      variance (fun ω => total M.toSamplerData n ω (completed n H)) (runLaw M.toSamplerData n))
      atTop (𝓝 (evidenceAsymptoticVariance M H)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [scaled_evidenceVariance_uniform M (scalarEvidenceTests M) hH hε] with n hn
  have hm : MemLp (fun ω => total M.toSamplerData n ω (completed n H)) 2 (runLaw M.toSamplerData n) :=
    .of_bound (measurable_total M.toSamplerData n _).aestronglyMeasurable (1+|M.evidence|)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]
        have h := abs_sub_le (total M.toSamplerData n ω (completed n H)) M.evidence 0
        simp only [sub_zero] at h
        exact h.trans (add_le_add (abs_total_sub_evidence_le_one M n ω _) le_rfl))
  rw [Real.dist_eq, variance_eq_sub hm]
  simpa only [sq, Pi.pow_apply, covEntry, observation] using hn ⟨H,hH,le_rfl⟩

/-- Relative consistency for the variance of the exact completed total,
including horizon zero. -/
theorem g3CompletedEvidenceVariance_ratio (hH : 0 ≤ H) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω |
      ε ≤ |(g3EvidenceVariance M n (completed n H) ω / population n) /
        variance (fun ω => total M.toSamplerData n ω (completed n H)) (runLaw M.toSamplerData n) - 1|})
      atTop (𝓝 0) := by
  have hv := limitCov_evidence_pos M (scalarEvidenceTests M) hH
  rw [limitCov_evidence_diagonal M _ hH] at hv
  simpa only [div_div] using varianceRatio_of_common_limit (runLaw M.toSamplerData)
    (fun n => g3EvidenceVariance M n (completed n H)) _ hv (scaled_completed_variance M hH)
    (g3CompletedEvidenceVariance_rowL2 M hH).prob ε hε

theorem g3CompletedEvidence_standardNormal (hH : 0 ≤ H) :
    TendstoInDistribution (fun n ω => (total M.toSamplerData n ω (completed n H) - M.evidence) /
      g3EvidenceSE M n (completed n H) ω) atTop id (runLaw M.toSamplerData)
      (gaussianReal 0 1) := by
  have h := studentized_gaussian_rows (limitCov_evidence_pos M (scalarEvidenceTests M) hH)
    (completedEvidence_terminal_clt M (scalarEvidenceTests M) hH)
    (fun n => measurable_g3EvidenceVariance M n (completed n H))
    (by simpa only [limitCov_evidence_diagonal M _ hH] using
      (g3CompletedEvidenceVariance_rowL2 M hH).prob)
  simpa only [g3EvidenceSE, div_div_eq_mul_div, mul_comm (Real.sqrt _)] using h

theorem g3CompletedLogEvidence_standardNormal (hH : 0 ≤ H) :
    TendstoInDistribution (fun n ω => total M.toSamplerData n ω (completed n H) *
      (Real.log (total M.toSamplerData n ω (completed n H)) - Real.log M.evidence) /
      g3EvidenceSE M n (completed n H) ω) atTop id (runLaw M.toSamplerData)
      (gaussianReal 0 1) :=
  observed_log_pivot (Z := fun n ω => total M.toSamplerData n ω (completed n H))
    (S := fun n => g3EvidenceSE M n (completed n H))
    (remainderCentre_zero M ▸ remainderCentre_pos M le_rfl)
    (fun n => measurable_total _ n _)
    (fun _ => completedEvidence_randomIndex_lln M hH (fun n _ => completed n H) (fun _ _ => le_rfl))
    (g3CompletedEvidence_standardNormal M hH)

end ParticleReview
