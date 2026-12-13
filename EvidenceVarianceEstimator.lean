module

public import EvidenceVarianceConsistency
public import EvidenceStudentization

/-! # Scalar C1 variance and studentized evidence at a positive fixed horizon -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option synthInstance.maxSize 4096
namespace NestedSampling
open EvidenceAuxiliary
variable {d m l : ℕ}

/-- The auxiliary input contains the inner streams for the recorded initial
labels, the independent birth pairs and a single shared calibration sample. -/
abbrev EvidenceVarianceAux (M : Model d) (H : ℝ) (n : ℕ) :=
  (InitialStreams n (evidenceInnerSize n) (EvidenceInnerNoise M) ×
    BirthSample d (n+2) (evidenceInnerSize n) (EvidenceInnerNoise M)) ×
    EvidenceCalibrationSample M H n

def evidenceVarianceAuxLaw (M : Model d) (H : ℝ) (n : ℕ) : Measure (EvidenceVarianceAux M H n) :=
  ((initialStreamLaw n (evidenceInnerSize n) (evidenceInnerLaw M)).prod
    (birthLaw M H (n+2) (evidenceInnerSize n) (evidenceInnerLaw M))).prod (evidenceFitLaw M H n)

theorem evidenceVarianceAuxLaw_probability (M : Model d) {H : ℝ} (hH : 0 < H) (n : ℕ) :
    IsProbabilityMeasure (evidenceVarianceAuxLaw M H n) := by
  have := birthLaw_probability M hH (n+2) (evidenceInnerSize n) (evidenceInnerLaw M)
  unfold evidenceVarianceAuxLaw
  infer_instance

/-- Only the parentheses of the product space change. In particular the same
run supplies the completed total and every original initial label. -/
def evidenceVarianceRow (M : Model d) (H : ℝ) (n : ℕ)
    (p : Noise M.toSamplerData n × EvidenceVarianceAux M H n) :
    EvidenceSamplingRow M n × EvidenceCalibrationSample M H n :=
  (((p.1,p.2.1.1),p.2.1.2),p.2.2)

theorem evidenceVarianceRow_preserving (M : Model d) {H : ℝ} (hH : 0 < H) (n : ℕ) :
    MeasurePreserving (evidenceVarianceRow M H n)
      ((runLaw M.toSamplerData n).prod (evidenceVarianceAuxLaw M H n))
      ((evidenceSamplingLaw M H n).prod (evidenceFitLaw M H n)) := by
  let R := runLaw M.toSamplerData n
  let I := initialStreamLaw n (evidenceInnerSize n) (evidenceInnerLaw M)
  let P := birthLaw M H (n+2) (evidenceInnerSize n) (evidenceInnerLaw M)
  let C := evidenceFitLaw M H n
  have : IsProbabilityMeasure P := birthLaw_probability M hH _ _ _
  have h₁ := (measurePreserving_prodAssoc R (I.prod P) C).symm
  have h₂ := (measurePreserving_prodAssoc R I P).symm.prod (MeasurePreserving.id C)
  exact h₂.comp h₁

/-- C1 (52, 54). An estimate of the asymptotic variance of the root-population
fluctuation of the completed evidence. -/
def evidenceVarianceEstimate (M : Model d) (H : ℝ) (n : ℕ) :
    Noise M.toSamplerData n × EvidenceVarianceAux M H n → ℝ :=
  fittedRowVariance M H n ∘ evidenceVarianceRow M H n

theorem measurable_evidenceVarianceEstimate (M : Model d) (H : ℝ) (n : ℕ) :
    Measurable (evidenceVarianceEstimate M H n) :=
  (measurable_fittedRowVariance M H n).comp
    (((measurable_fst.prodMk measurable_snd.fst.fst).prodMk measurable_snd.fst.snd).prodMk
      measurable_snd.snd)

theorem EvidenceAuxiliary.sampledVariance_nonneg {Ω : Type*} (M : Model d)
    (X : Fin m → Point d) (n : ℕ) {H : ℝ} (hH : 0 ≤ H) (J K : ℕ)
    (W : (ℝ × Point d) × Ω → ℝ) (p : SamplingRow M n J K Ω) :
    0 ≤ sampledVariance M X n H J K W p := by
  unfold sampledVariance
  refine add_nonneg ?_ (innovation_nonneg hH _ _)
  unfold initialEstimate sampleVariance
  apply div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  push_cast
  linarith

/-- Nonnegativity is pointwise, including auxiliary outcomes of probability zero. -/
theorem evidenceVarianceEstimate_nonneg (M : Model d) {H : ℝ} (hH : 0 ≤ H) (n : ℕ)
    (p : Noise M.toSamplerData n × EvidenceVarianceAux M H n) :
    0 ≤ evidenceVarianceEstimate M H n p := by
  unfold evidenceVarianceEstimate Function.comp fittedRowVariance
  exact sampledVariance_nonneg M _ n hH _ _ _ _

/-- Estimated standard error on the original evidence scale. -/
def evidenceStandardError (M : Model d) (H : ℝ) (n : ℕ)
    (p : Noise M.toSamplerData n × EvidenceVarianceAux M H n) : ℝ :=
  Real.sqrt (evidenceVarianceEstimate M H n p) / Real.sqrt (population n)

/-- The delta-method standard error uses the same completed total as the pivot. -/
def logEvidenceStandardError (M : Model d) (H : ℝ) (n : ℕ)
    (p : Noise M.toSamplerData n × EvidenceVarianceAux M H n) : ℝ :=
  evidenceStandardError M H n p / total M.toSamplerData n p.1 (completed n H)

theorem evidenceStandardError_pivot (M : Model d) (H : ℝ) (n : ℕ)
    (p : Noise M.toSamplerData n × EvidenceVarianceAux M H n) :
    (total M.toSamplerData n p.1 (completed n H) - M.evidence) / evidenceStandardError M H n p =
      Real.sqrt (population n) * (total M.toSamplerData n p.1 (completed n H) - M.evidence) /
        Real.sqrt (evidenceVarianceEstimate M H n p) := by
  rw [evidenceStandardError, div_div_eq_mul_div, mul_comm]

theorem logEvidenceStandardError_pivot (M : Model d) (H : ℝ) (n : ℕ)
    (p : Noise M.toSamplerData n × EvidenceVarianceAux M H n) :
    (Real.log (total M.toSamplerData n p.1 (completed n H)) - Real.log M.evidence) /
      logEvidenceStandardError M H n p =
      Real.sqrt (population n) * total M.toSamplerData n p.1 (completed n H) *
        (Real.log (total M.toSamplerData n p.1 (completed n H)) - Real.log M.evidence) /
        Real.sqrt (evidenceVarianceEstimate M H n p) := by
  rw [logEvidenceStandardError, evidenceStandardError, div_div_eq_mul_div, div_div_eq_mul_div]
  ring

/-- C1 (70) on the joint law of the actual run and the independent auxiliary draws. -/
theorem evidenceVarianceEstimate_consistent (M : Model d) (F : Tests M m l)
    {H : ℝ} (hH : 0 < H) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => ((runLaw M.toSamplerData n).prod (evidenceVarianceAuxLaw M H n))
      {p | ε ≤ |evidenceVarianceEstimate M H n p - limitCov M F H .evidence H .evidence|})
      atTop (𝓝 0) := by
  refine (fittedRowVariance_consistent M F hH ε hε).congr fun n => ?_
  have hm : MeasurableSet {p | ε ≤ |fittedRowVariance M H n p -
      limitCov M F H .evidence H .evidence|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp
      ((measurable_fittedRowVariance M H n).sub_const _))
  exact ((evidenceVarianceRow_preserving M hH n).measure_preimage hm.nullMeasurableSet).symm

/-- C1 (5) for the implemented scalar estimator and the completed total. -/
theorem completedEvidence_fitted_studentized_clt (M : Model d) (F : Tests M m l)
    {H : ℝ} (hH : 0 < H) :
    letI := evidenceVarianceAuxLaw_probability M hH
    TendstoInDistribution (fun n p => Real.sqrt (population n) *
      (total M.toSamplerData n p.1 (completed n H) - M.evidence) /
      Real.sqrt (evidenceVarianceEstimate M H n p)) atTop id
      (fun n => (runLaw M.toSamplerData n).prod (evidenceVarianceAuxLaw M H n))
      (gaussianReal 0 1) := by
  have : ∀ n, IsProbabilityMeasure (evidenceVarianceAuxLaw M H n) :=
    evidenceVarianceAuxLaw_probability M hH
  exact completedEvidence_studentized_clt (evidenceVarianceAuxLaw M H) M F hH.le
    (evidenceVarianceEstimate M H) (measurable_evidenceVarianceEstimate M H)
    (evidenceVarianceEstimate_consistent M F hH)

/-- C1 (79). The log pivot uses the observed total in the scale factor. -/
theorem completedLogEvidence_fitted_studentized_clt (M : Model d) (F : Tests M m l)
    {H : ℝ} (hH : 0 < H) :
    letI := evidenceVarianceAuxLaw_probability M hH
    TendstoInDistribution (fun n p => Real.sqrt (population n) *
      total M.toSamplerData n p.1 (completed n H) *
      (Real.log (total M.toSamplerData n p.1 (completed n H)) - Real.log M.evidence) /
      Real.sqrt (evidenceVarianceEstimate M H n p)) atTop id
      (fun n => (runLaw M.toSamplerData n).prod (evidenceVarianceAuxLaw M H n))
      (gaussianReal 0 1) := by
  have : ∀ n, IsProbabilityMeasure (evidenceVarianceAuxLaw M H n) :=
    evidenceVarianceAuxLaw_probability M hH
  exact completedLogEvidence_studentized_clt (evidenceVarianceAuxLaw M H) M F hH.le
    (evidenceVarianceEstimate M H) (measurable_evidenceVarianceEstimate M H)
    (evidenceVarianceEstimate_consistent M F hH)

end NestedSampling
