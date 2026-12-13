module

public import EvidenceResponseVariance
public import EvidenceInitialVarianceEstimator
public import EvidenceStudentization
public import EvidenceAuxiliaryPairs
public import EvidencePositiveEvolution
public import EvidenceVarianceEstimator
public import EvidenceRecordedStop
public import EvidenceRecordedCalibration
public import EvidencePrefixResponsePivot
public import EvidencePrefixGridVariance
public import EvidenceVarianceContinuity
public import EvidenceReportedMoments
public import EvidenceWithinRunPivots
public import EvidenceEmpiricalTransitionLimit

/-! # Evidence variance and inference for the physical sampler

The plug-in standard error uses the reported run's own records through the
first strict hit. Its studentized evidence has a standard-normal limit.
`EvidenceVarianceEstimator` provides the scalar C1 benchmark with independent
auxiliary simulation. The prefix results use the original sampler law.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter

namespace NestedSampling
variable {d m l : ℕ}

/-- Population variance targeted by a scalar C1 evidence-variance estimator. -/
def evidenceAsymptoticVariance (M : Model d) (t : ℝ) : ℝ :=
  testCov (fun h => ∫ x, h x ∂M.prior) (evidenceResponse M 0 t) (evidenceResponse M 0 t) +
  ∫ s in Ioo 0 t, testCov (fluidLiveMean M s) (evidenceResponse M s t) (evidenceResponse M s t)

/-- The scalar target agrees with the variance in the challenge for every
admissible observation family. -/
theorem limitCov_evidence_diagonal (M : Model d) (F : Tests M m l) {t : ℝ} (ht : 0 ≤ t) :
    limitCov M F t .evidence t .evidence = evidenceAsymptoticVariance M t := by
  simpa only [evidenceAsymptoticVariance, min_self] using limitCov_evidence_eq_response M F ht ht

@[simp] theorem evidenceAsymptoticVariance_zero (M : Model d) :
    evidenceAsymptoticVariance M 0 = testCov (fun h => ∫ x, h x ∂M.prior) M.likelihood M.likelihood := by
  have he : evidenceResponse M 0 0 = M.likelihood := funext fun x => by simp [evidenceResponse, r]
  simp [evidenceAsymptoticVariance, he]

/-- An observable standard error for the exact completed statistic at the
initial event, using only that run's original cloud. -/
theorem completedEvidence_initialVariance_pivot (M : Model d) :
    TendstoInDistribution (fun n ω => Real.sqrt (population n) *
      (total M.toSamplerData n ω 0 - M.evidence) / Real.sqrt (initialEvidenceVariance M n ω))
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 1) := by
  have hL : M.toSamplerData.likelihood = M.likelihood := rfl
  simpa only [total_zero, Model.evidence, hL] using initialEvidence_studentized_clt M

/-- Uniform convergence of the exact completed-evidence row variance, with the
same normalization as the plug-in target. -/
theorem scaled_evidenceVariance_uniform (M : Model d) (F : Tests M m l) {H : ℝ}
    (hH : 0 ≤ H) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t : ClockInterval H,
      |population n * covEntry (runLaw M.toSamplerData n) (observation M F n) t .evidence t .evidence -
        evidenceAsymptoticVariance M t| < ε := by
  obtain ⟨_, _, _, _, _, hobs, _⟩ := generalJointCLT M F H hH
  filter_upwards [hobs.covariance ε hε] with n hn
  intro t
  simpa only [limitCov_evidence_diagonal M F t.2.1] using hn t t .evidence .evidence

open scoped Topology

/-- The constant one and likelihood suffice for scalar evidence inference. -/
def scalarEvidenceTests (M : Model d) : Tests M 0 2 where
  base i := if i = 0 then fun _ => 1 else M.likelihood
  continuous_base i := by
    split
    · exact continuous_const
    · exact (((M.V_smooth.continuous.div_const 2).rpow_const
        (fun _ => Or.inr M.b_pos.le)).neg).rexp
  bounded_base i := by
    refine ⟨1, fun x => ?_⟩
    split
    · simp
    · simpa only [abs_of_pos (M.likelihood_pos x)] using M.likelihood_le_one x
  oneIndex := 0
  likelihoodIndex := 1
  one_eq := rfl
  likelihood_eq := rfl
  record := Fin.elim0
  record_span i := Fin.elim0 i

/-- At a fixed horizon the recorded prefix estimates the scalar variance
of the root-population scaled evidence fluctuation. -/
theorem completedEvidenceVariance_consistent (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |withinRunEvidenceVariance M n (completed n H)
        (recordedEvidencePrefix M.toSamplerData n (completed n H) ω) -
        evidenceAsymptoticVariance M H|}) atTop (𝓝 0) := by
  simpa only [limitCov_evidence_diagonal M (scalarEvidenceTests M) hH] using
    withinRunEvidenceVariance_consistent M (scalarEvidenceTests M) hH ε hε

/-- The prefix at the first strict stop estimates the scalar variance at
the deterministic crossing. -/
theorem reportedEvidenceVariance_consistent (M : Model d) {δ t : ℝ} (hδ : 0 < δ)
    (ht : 0 < t) (heq : remainderCentre M t = δ * deadCentre M t) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |recordedStopVariance M.toSamplerData δ (withinRunEvidenceVariance M) n ω -
        evidenceAsymptoticVariance M t|}) atTop (𝓝 0) := by
  simpa only [limitCov_evidence_diagonal M (scalarEvidenceTests M) ht.le] using
    withinRunStoppedVariance_consistent M (scalarEvidenceTests M) hδ ht heq ε hε

/-- For the uncapped reported total itself, the scaled bias vanishes and the
scaled row variance converges to the same scalar targeted by the prefix fit. -/
theorem reportedEvidence_bias_variance_tendsto (M : Model d) {δ t : ℝ} (hδ : 0 < δ)
    (ht : 0 < t) (heq : remainderCentre M t = δ * deadCentre M t) :
    Tendsto (fun n => Real.sqrt (population n) *
      ((∫ ω, stoppedTotal M hδ n ω ∂runLaw M.toSamplerData n) - M.evidence)) atTop (𝓝 0) ∧
    Tendsto (fun n => population n * variance (stoppedTotal M hδ n) (runLaw M.toSamplerData n))
      atTop (𝓝 (evidenceAsymptoticVariance M t)) := by
  simpa only [limitCov_evidence_diagonal M (scalarEvidenceTests M) ht.le] using
    stoppedEvidence_bias_variance_tendsto M (scalarEvidenceTests M) hδ ht heq

/-- Convergence of an estimated and a deterministic row variance to the
same strictly positive target gives consistency of their ratio. -/
theorem varianceRatio_of_common_limit {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) (X : (n : ℕ) → Ω n → ℝ) (w : ℕ → ℝ)
    {v : ℝ} (hv : 0 < v) (hw : Tendsto w atTop (𝓝 v))
    (hX : ∀ e : ℝ, 0 < e → Tendsto (fun n => P n {ω | e ≤ |X n ω - v|}) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => P n {ω | ε ≤ |X n ω / w n - 1|}) atTop (𝓝 0) := by
  let η := ε * v / 4
  have hη : 0 < η := by dsimp [η]; positivity
  have hfit := hX η hη
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hfit
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [(Metric.tendsto_nhds.mp hw) _ (lt_min (half_pos hv) hη)] with n hn
  rw [Real.dist_eq] at hn
  have hhalf : v/2 < w n := by linarith [(abs_lt.mp (lt_of_lt_of_le hn (min_le_left ..))).1]
  have hwpos := (half_pos hv).trans hhalf
  apply measure_mono
  intro ω
  simp only [Set.mem_ofPred_eq]
  contrapose!
  intro hω
  change |X n ω - v| < η at hω
  change |_ / w n - 1| < ε
  rw [div_sub_one hwpos.ne', abs_div, abs_of_pos hwpos, div_lt_iff₀ hwpos]
  have hdiff := abs_sub_le (X n ω) v (w n)
  rw [abs_sub_comm v (w n)] at hdiff
  exact hdiff.trans_lt ((add_lt_add hω (hn.trans_le (min_le_right ..))).trans_le
    (by dsimp [η]; nlinarith [mul_le_mul_of_nonneg_left hhalf.le hε.le]))

/-- The prefix estimate on the original evidence scale divided by the actual
variance of the reported total converges to one under the physical row laws. -/
theorem reportedEvidenceVariance_ratio_consistent (M : Model d) {δ : ℝ} (hδ : 0 < δ)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω |
      ε ≤ |(recordedStopVariance M.toSamplerData δ (withinRunEvidenceVariance M) n ω / population n) /
        variance (stoppedTotal M hδ n) (runLaw M.toSamplerData n) - 1|}) atTop (𝓝 0) := by
  obtain ⟨t,ht,heq,-⟩ := exists_unique_evidenceCrossing M hδ
  let v := evidenceAsymptoticVariance M t
  let w := fun n => population n * variance (stoppedTotal M hδ n) (runLaw M.toSamplerData n)
  have hv : 0 < v := by
    simpa only [v, limitCov_evidence_diagonal M (scalarEvidenceTests M) ht.le] using
      limitCov_evidence_pos M (scalarEvidenceTests M) ht.le
  simpa only [div_div, w] using varianceRatio_of_common_limit (runLaw M.toSamplerData)
    (recordedStopVariance M.toSamplerData δ (withinRunEvidenceVariance M)) w hv
    (reportedEvidence_bias_variance_tendsto M hδ ht heq).2
    (reportedEvidenceVariance_consistent M hδ ht heq) ε hε

/-- Scalar evidence pivot through the last completed event at a fixed horizon. -/
theorem completedEvidence_standardNormal (M : Model d) {H : ℝ} (hH : 0 ≤ H) :
    TendstoInDistribution (fun n ω => (total M.toSamplerData n ω (completed n H) - M.evidence) /
      withinRunCompletedStandardError M H n ω) atTop id (runLaw M.toSamplerData)
      (gaussianReal 0 1) :=
  withinRunCompletedEvidence_standardNormal M (scalarEvidenceTests M) hH

/-- Scalar log-evidence pivot through the same completed event. -/
theorem completedLogEvidence_standardNormal (M : Model d) {H : ℝ} (hH : 0 ≤ H) :
    TendstoInDistribution (fun n ω => total M.toSamplerData n ω (completed n H) *
      (Real.log (total M.toSamplerData n ω (completed n H)) - Real.log M.evidence) /
      withinRunCompletedStandardError M H n ω) atTop id (runLaw M.toSamplerData)
      (gaussianReal 0 1) :=
  withinRunCompletedLogEvidence_standardNormal M (scalarEvidenceTests M) hH

/-- Studentized evidence from the reported run at any positive threshold. -/
theorem reportedEvidence_standardNormal (M : Model d) {δ : ℝ} (hδ : 0 < δ) :
    TendstoInDistribution (fun n ω => (stoppedTotal M hδ n ω - M.evidence) /
      withinRunReportedStandardError M δ n ω) atTop id (runLaw M.toSamplerData)
      (gaussianReal 0 1) :=
  withinRunReportedEvidence_standardNormal M (scalarEvidenceTests M) hδ

/-- Studentized log evidence using the observed total for the log-scale
standard error at the first strict stop. -/
theorem reportedLogEvidence_standardNormal (M : Model d) {δ : ℝ} (hδ : 0 < δ) :
    TendstoInDistribution (fun n ω => stoppedTotal M hδ n ω *
      (Real.log (stoppedTotal M hδ n ω) - Real.log M.evidence) /
      withinRunReportedStandardError M δ n ω) atTop id (runLaw M.toSamplerData)
      (gaussianReal 0 1) :=
  withinRunReportedLogEvidence_standardNormal M (scalarEvidenceTests M) hδ

end NestedSampling
