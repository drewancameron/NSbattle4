module

public import EvidenceInference
public import EvidenceAnchorFit
public import EvidenceAnchorTransfer
import StoppedEvidenceLLN

/-! # Evidence inference using a growing subset of the recorded initialization

Given the model and its finite Metropolis transition, the fit uses the selected
initial positions and the physical event index. For a reported estimate the
full run determines the first strict hit and completed total. The standard error
uses the physical population size. Import this module for the dense and anchor fits. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace NestedSampling
variable {d : ℕ}

def subsampledEvidenceVariance (M : Model d) (B : AnchorBudget) (n k : ℕ)
    (X : Label n → Point d) : ℝ :=
  anchorEvidenceVariance M (B.row n) (completed (B.row n) ((k:ℝ)/population n)) (B.cloud n X)

/-- Integer formula used to replay the anchor grid at the physical event. -/
theorem subsampledEvidenceVariance_eq_integer_grid (M : Model d) (B : AnchorBudget) (n k : ℕ)
    (X : Label n → Point d) :
    subsampledEvidenceVariance M B n k X =
      anchorEvidenceVariance M (B.row n) (((B.row n+2)*k)/(n+2)) (B.cloud n X) := by
  rw [subsampledEvidenceVariance, anchor_completed_event]

def subsampledReportedVariance (M : Model d) (B : AnchorBudget) (δ : ℝ) (n : ℕ)
    (ω : Noise M.toSamplerData n) : ℝ :=
  subsampledEvidenceVariance M B n (stopIndex M.toSamplerData n ω δ) ω.1

private theorem measurable_fit (M : Model d) (B : AnchorBudget) (n k : ℕ) :
    Measurable (subsampledEvidenceVariance M B n k) :=
  (measurable_anchorEvidenceVariance M _ _).comp (B.measurable_cloud n)

private theorem measurable_random_event {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    (X : Ω → A) (K : Ω → ℕ) (f : ℕ → A → ℝ)
    (hX : Measurable X) (hK : Measurable K) (hf : ∀ j, Measurable (f j)) :
    Measurable (fun ω => f (K ω) (X ω)) := by
  have hm := measurable_from_prod_countable_left (f := fun p : A × ℕ => f p.2 p.1) hf
  exact hm.comp (hX.prodMk hK)

theorem measurable_subsampledReportedVariance (M : Model d) (B : AnchorBudget) (δ : ℝ) (n : ℕ) :
    Measurable (subsampledReportedVariance M B δ n) :=
  measurable_random_event (Ω := Noise M.toSamplerData n) (A := Label n → Point d) Prod.fst
    (fun ω => stopIndex M.toSamplerData n ω δ) (subsampledEvidenceVariance M B n)
    measurable_fst (measurable_stopIndex M.toSamplerData n δ) (measurable_fit M B n)

private theorem subsampled_at_clock (M : Model d) (B : AnchorBudget)
    (K : (n : ℕ) → Noise M.toSamplerData n → ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hK : ∀ e : ℝ, 0 < e → Tendsto (fun n => runLaw M.toSamplerData n
      {ω | e ≤ |(K n ω:ℝ)/population n - t|}) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |subsampledEvidenceVariance M B n (K n ω) ω.1 - evidenceAsymptoticVariance M t|})
      atTop (𝓝 0) := by
  apply anchorVariance_at_random_index M.toSamplerData B (anchorEvidenceVariance M)
    (measurable_anchorEvidenceVariance M) K ht hK _ (fun _ => anchorEvidenceVariance_horizon_bound M) ε hε
  simpa only [limitCov_evidence_diagonal M (scalarEvidenceTests M) ht] using
    anchorEvidenceVariance_consistent M (scalarEvidenceTests M) ht

theorem subsampledCompletedEvidenceVariance_consistent (M : Model d) (B : AnchorBudget)
    {H : ℝ} (hH : 0 ≤ H) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω |
      ε ≤ |subsampledEvidenceVariance M B n (completed n H) ω.1 - evidenceAsymptoticVariance M H|})
      atTop (𝓝 0) := by
  apply subsampled_at_clock M B (fun n _ => completed n H) hH _ ε hε
  intro e he
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  apply tendsto_const_nhds.congr'
  filter_upwards [(Tendsto.const_div_atTop hN (1:ℝ)).eventually_lt_const he] with n hn
  have hr := completed_time_rounding n hH
  have hgood : |(completed n H:ℝ)/population n-H| < e := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hr.1.2)]
    exact hr.2.trans_lt hn
  simp [hgood.not_ge]

theorem subsampledReportedEvidenceVariance_consistent (M : Model d) (B : AnchorBudget) {δ t : ℝ}
    (hδ : 0 < δ) (ht : 0 < t) (heq : remainderCentre M t = δ * deadCentre M t)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω |
      ε ≤ |subsampledReportedVariance M B δ n ω - evidenceAsymptoticVariance M t|})
      atTop (𝓝 0) :=
  subsampled_at_clock M B (fun n ω => stopIndex M.toSamplerData n ω δ) ht.le
    (fun _ => stopIndexLLN M hδ ht heq) ε hε

/-- Relative consistency for the actual row variance at the uncapped report. -/
theorem subsampledReportedEvidenceVariance_ratio_consistent (M : Model d) (B : AnchorBudget)
    {δ : ℝ} (hδ : 0 < δ) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω |
      ε ≤ |(subsampledReportedVariance M B δ n ω / population n) /
        variance (stoppedTotal M hδ n) (runLaw M.toSamplerData n) - 1|}) atTop (𝓝 0) := by
  obtain ⟨t,ht,heq,-⟩ := exists_unique_evidenceCrossing M hδ
  have hv := limitCov_evidence_pos M (scalarEvidenceTests M) ht.le
  rw [limitCov_evidence_diagonal M _ ht.le] at hv
  simpa only [div_div] using varianceRatio_of_common_limit (runLaw M.toSamplerData)
    (subsampledReportedVariance M B δ) _ hv (reportedEvidence_bias_variance_tendsto M hδ ht heq).2
    (subsampledReportedEvidenceVariance_consistent M B hδ ht heq) ε hε

/-- Scale the fitted root-N variance using the size of the physical row. -/
def subsampledStandardError (M : Model d) (B : AnchorBudget) (n k : ℕ) (X : Label n → Point d) : ℝ :=
  Real.sqrt (subsampledEvidenceVariance M B n k X) / Real.sqrt (population n)

def subsampledReportedStandardError (M : Model d) (B : AnchorBudget) (δ : ℝ) (n : ℕ)
    (ω : Noise M.toSamplerData n) : ℝ :=
  Real.sqrt (subsampledReportedVariance M B δ n ω) / Real.sqrt (population n)

theorem subsampledCompletedEvidence_standardNormal (M : Model d) (B : AnchorBudget)
    {H : ℝ} (hH : 0 ≤ H) :
    TendstoInDistribution (fun n ω => (total M.toSamplerData n ω (completed n H) - M.evidence) /
      subsampledStandardError M B n (completed n H) ω.1) atTop id (runLaw M.toSamplerData)
      (gaussianReal 0 1) := by
  have h := studentized_gaussian_rows (limitCov_evidence_pos M (scalarEvidenceTests M) hH)
    (completedEvidence_terminal_clt M (scalarEvidenceTests M) hH)
    (fun n => (measurable_fit M B n (completed n H)).comp measurable_fst)
    (by simpa only [Function.comp_apply, limitCov_evidence_diagonal M _ hH] using
          subsampledCompletedEvidenceVariance_consistent M B hH)
  simpa only [subsampledStandardError, div_div_eq_mul_div, mul_comm (Real.sqrt _),
    Function.comp_apply] using h

theorem subsampledReportedEvidence_standardNormal (M : Model d) (B : AnchorBudget) {δ : ℝ} (hδ : 0 < δ) :
    TendstoInDistribution (fun n ω => (stoppedTotal M hδ n ω - M.evidence) /
      subsampledReportedStandardError M B δ n ω) atTop id (runLaw M.toSamplerData) (gaussianReal 0 1) := by
  obtain ⟨t,ht,heq,-⟩ := exists_unique_evidenceCrossing M hδ
  obtain ⟨_,_,_,_,_,_,_,hstop⟩ := generalJointCLT M (scalarEvidenceTests M) (t+1) (by linarith)
  obtain ⟨u,_,_,hu,_,_,hc⟩ := hstop δ hδ
  obtain rfl := hu t ht heq
  have h := studentized_gaussian_rows (limitCov_evidence_pos M (scalarEvidenceTests M) ht.le)
    (hc (by linarith)).2 (measurable_subsampledReportedVariance M B δ)
    (by simpa only [limitCov_evidence_diagonal M _ ht.le] using
          subsampledReportedEvidenceVariance_consistent M B hδ ht heq)
  simpa only [subsampledReportedStandardError, div_div_eq_mul_div, mul_comm (Real.sqrt _)] using h

theorem subsampledCompletedLogEvidence_standardNormal (M : Model d) (B : AnchorBudget)
    {H : ℝ} (hH : 0 ≤ H) :
    TendstoInDistribution (fun n ω => total M.toSamplerData n ω (completed n H) *
      (Real.log (total M.toSamplerData n ω (completed n H)) - Real.log M.evidence) /
      subsampledStandardError M B n (completed n H) ω.1) atTop id (runLaw M.toSamplerData)
      (gaussianReal 0 1) := by
  apply observed_log_pivot (Z := fun n ω => total M.toSamplerData n ω (completed n H))
    (S := fun n ω => subsampledStandardError M B n (completed n H) ω.1)
    (remainderCentre_zero M ▸ remainderCentre_pos M le_rfl)
    (fun n => measurable_total _ n _) _ (subsampledCompletedEvidence_standardNormal M B hH)
  exact fun _ => completedEvidence_randomIndex_lln M hH (fun n _ => completed n H) (fun _ _ => le_rfl)

theorem subsampledReportedLogEvidence_standardNormal (M : Model d) (B : AnchorBudget) {δ : ℝ} (hδ : 0 < δ) :
    TendstoInDistribution (fun n ω => stoppedTotal M hδ n ω *
      (Real.log (stoppedTotal M hδ n ω) - Real.log M.evidence) / subsampledReportedStandardError M B δ n ω)
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 1) :=
  observed_log_pivot (Z := stoppedTotal M hδ) (S := subsampledReportedStandardError M B δ)
    (remainderCentre_zero M ▸ remainderCentre_pos M le_rfl) (measurable_stoppedTotal M hδ)
    (fun _ => stoppedEvidenceLLN M hδ) (subsampledReportedEvidence_standardNormal M B hδ)

end NestedSampling
