module
public import EvidenceWithinRunConsistency
public import EvidenceStudentization
import StoppedEvidenceLLN
import Mathlib.Analysis.Calculus.DSlope

/-! # Evidence and log-evidence pivots from one recorded run

Both log pivots use the observed completed total as the multiplier in C1 (79).
The strict stop uses the prefix through the first hit, including its replacement.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory Filter
open scoped Topology
namespace NestedSampling
variable {d m l : ℕ}

/-- Standard error from the position prefix through the last completed event. -/
def withinRunCompletedStandardError (M : Model d) (H : ℝ) (n : ℕ)
    (ω : Noise M.toSamplerData n) : ℝ :=
  Real.sqrt (withinRunEvidenceVariance M n (completed n H)
    (recordedEvidencePrefix M.toSamplerData n (completed n H) ω)) / Real.sqrt (population n)

theorem measurable_withinRunCompletedStandardError (M : Model d) (H : ℝ) (n : ℕ) :
    Measurable (withinRunCompletedStandardError M H n) :=
  ((measurable_withinRunEvidenceVariance M n (completed n H)).comp
    (measurable_recordedEvidencePrefix M.toSamplerData n (completed n H))).sqrt.div_const _

/-- Fixed-horizon evidence pivot for the physical row, including horizon zero. -/
theorem withinRunCompletedEvidence_standardNormal (M : Model d) (F : Tests M m l)
    {H : ℝ} (hH : 0 ≤ H) :
    TendstoInDistribution (fun n ω => (total M.toSamplerData n ω (completed n H) - M.evidence) /
      withinRunCompletedStandardError M H n ω) atTop id (runLaw M.toSamplerData)
      (gaussianReal 0 1) := by
  have h := studentized_gaussian_rows (limitCov_evidence_pos M F hH)
    (completedEvidence_terminal_clt M F hH)
    (fun n => (measurable_withinRunEvidenceVariance M n (completed n H)).comp
      (measurable_recordedEvidencePrefix M.toSamplerData n (completed n H)))
    (withinRunEvidenceVariance_consistent M F hH)
  simpa only [withinRunCompletedStandardError, div_div_eq_mul_div, mul_comm (Real.sqrt _),
    Function.comp_apply] using h

/-- The observed total converts a consistent evidence pivot to log scale. -/
theorem observed_log_pivot {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Z S : (n : ℕ) → Ω n → ℝ} {z : ℝ} (hz : 0 < z)
    (hm : ∀ n, Measurable (Z n))
    (hc : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε ≤ |Z n ω - z|}) atTop (𝓝 0))
    (hp : TendstoInDistribution (fun n ω => (Z n ω - z) / S n ω) atTop id μ
      (gaussianReal 0 1)) :
    TendstoInDistribution (fun n ω => Z n ω * (Real.log (Z n ω) - Real.log z) / S n ω)
      atTop id μ (gaussianReal 0 1) := by
  let g := fun x => x * dslope Real.log z x
  have hg : ContinuousAt g z :=
    continuousAt_id.mul (continuousAt_dslope_same.mpr (Real.differentiableAt_log hz.ne'))
  have hmg : Measurable g := measurable_id.mul (measurable_logSlope z)
  have h := continuous_comp_slutsky_rows (g := fun p : ℝ × ℝ => p.1 * p.2) (c := g z)
    (by fun_prop) hp (fun n => hmg.comp (hm n)) (by
      intro ε hε
      obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hg ε hε
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hc δ hδ) (fun _ => bot_le)
      intro n
      apply measure_mono
      intro ω hω
      by_contra hn
      change ε ≤ |g (Z n ω) - g z| at hω
      change ¬ δ ≤ |Z n ω - z| at hn
      exact (not_lt_of_ge hω) (by
        rw [← Real.dist_eq]
        apply hd
        rw [Real.dist_eq]
        exact lt_of_not_ge hn))
  apply h.congr
  · intro n
    apply ae_of_all
    intro ω
    dsimp [g]
    rw [show ∀ y : ℝ, Real.log y - Real.log z = (y - z) * dslope Real.log z y from
      fun y => (sub_smul_dslope Real.log z y).symm]
    ring
  · apply ae_of_all
    intro ω
    simp [g, Real.deriv_log, hz.ne']

/-- Log-evidence pivot at a fixed nonnegative horizon. -/
theorem withinRunCompletedLogEvidence_standardNormal (M : Model d) (F : Tests M m l)
    {H : ℝ} (hH : 0 ≤ H) :
    TendstoInDistribution (fun n ω => total M.toSamplerData n ω (completed n H) *
      (Real.log (total M.toSamplerData n ω (completed n H)) - Real.log M.evidence) /
      withinRunCompletedStandardError M H n ω) atTop id (runLaw M.toSamplerData)
      (gaussianReal 0 1) := by
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  exact observed_log_pivot (Z := fun n ω => total M.toSamplerData n ω (completed n H))
    (S := withinRunCompletedStandardError M H) hz
    (fun n => measurable_total M.toSamplerData n (completed n H))
    (fun _ => completedEvidence_randomIndex_lln M hH (fun n _ => completed n H)
      (fun _ _ => le_rfl)) (withinRunCompletedEvidence_standardNormal M F hH)

/-- Log-evidence pivot at the first strict stop for every positive threshold. -/
theorem withinRunReportedLogEvidence_standardNormal (M : Model d) (F : Tests M m l)
    {δ : ℝ} (hδ : 0 < δ) :
    TendstoInDistribution (fun n ω => stoppedTotal M hδ n ω *
      (Real.log (stoppedTotal M hδ n ω) - Real.log M.evidence) /
      withinRunReportedStandardError M δ n ω) atTop id (runLaw M.toSamplerData)
      (gaussianReal 0 1) := by
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  exact observed_log_pivot (Z := stoppedTotal M hδ) (S := withinRunReportedStandardError M δ)
    hz (measurable_stoppedTotal M hδ) (fun _ => stoppedEvidenceLLN M hδ)
    (withinRunReportedEvidence_standardNormal M F hδ)

end NestedSampling
