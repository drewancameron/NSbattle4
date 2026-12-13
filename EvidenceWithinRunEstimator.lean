module

public import EvidenceEmpiricalGridResponse
public import EvidencePrefixResponsePivot

/-! # A finite plug-in variance estimator for the reported run

The fit reuses the original prior particles for quadrature at every event.
The variance uses only the position record and deterministic model evaluations.
The fixed-horizon and first-strict-stop consistency theorems are in
`EvidenceWithinRunConsistency`.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace NestedSampling
variable {d m l : ℕ}

/-- Plug-in variance of the root-population evidence fluctuation after k
completed events. Both the fitted response and the finite variance sum use
this prefix. -/
def withinRunEvidenceVariance (M : Model d) (n k : ℕ) : EvidencePrefix d n k → ℝ :=
  prefixGridVariance (empiricalGridResponse M n k)

theorem measurable_withinRunEvidenceVariance (M : Model d) (n k : ℕ) :
    Measurable (withinRunEvidenceVariance M n k) :=
  measurable_prefixGridVariance (measurable_empiricalGridResponse M n k)

theorem withinRunEvidenceVariance_nonneg (M : Model d) (n k : ℕ) (ω : Noise M.toSamplerData n) :
    0 ≤ withinRunEvidenceVariance M n k (recordedEvidencePrefix M.toSamplerData n k ω) :=
  prefixGridVariance_nonneg_recorded M.toSamplerData ω _

/-- At the initial event the fit is exactly the likelihood, so this same
formula recovers the established divisor-N variance of the initial cloud. -/
@[simp] theorem withinRunEvidenceVariance_zero (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n) :
    withinRunEvidenceVariance M n 0 (recordedEvidencePrefix M.toSamplerData n 0 ω) =
      initialEvidenceVariance M n ω := by
  rw [withinRunEvidenceVariance, prefixGridVariance_zero, prefixLiveVariance_eq _ _ (le_refl 0)]
  have hzero : empiricalGridResponse M n 0 (recordedEvidencePrefix M.toSamplerData n 0 ω) 0 =
      M.likelihood := funext fun x => by simp [r]
  rw [hzero, testCov, initialEvidenceVariance, sq]

/-- Plug-in standard error of the reported total from the single run at
its first strict hit. The division by √N returns to the original scale. -/
def withinRunReportedStandardError (M : Model d) (δ : ℝ) (n : ℕ)
    (ω : Noise M.toSamplerData n) : ℝ :=
  Real.sqrt (recordedStopVariance M.toSamplerData δ (withinRunEvidenceVariance M) n ω) /
    Real.sqrt (population n)

theorem measurable_withinRunReportedStandardError (M : Model d) (δ : ℝ) (n : ℕ) :
    Measurable (withinRunReportedStandardError M δ n) :=
  (Real.continuous_sqrt.measurable.comp (measurable_recordedStopVariance M.toSamplerData δ
    (measurable_withinRunEvidenceVariance M) n)).div_const _

/-- Statistical accuracy required of the concrete fitted transition recursion.
It is measured on the realized initial and post-replacement clouds. -/
def WithinRunResponseAccurate (M : Model d) (t : ℝ) : Prop :=
  PrefixResponseErrorLocallyVanishes M t
    (fun n k p s => empiricalGridResponse M n k p (completed n s))

theorem withinRunStoppedVariance_consistent_of_accuracy (M : Model d) (F : Tests M m l)
    {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) (heq : remainderCentre M t = δ * deadCentre M t)
    (hfit : WithinRunResponseAccurate M t) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |recordedStopVariance M.toSamplerData δ (withinRunEvidenceVariance M) n ω -
        limitCov M F t .evidence t .evidence|}) atTop (𝓝 0) := by
  let G := fun n k (p : EvidencePrefix d n k) s => empiricalGridResponse M n k p (completed n s)
  have hm (n k) : Measurable (Function.uncurry (Function.uncurry (G n k))) :=
    measurable_prefixGridResponse (measurable_empiricalGridResponse M n k)
  have he : (fun n k => prefixEvidenceVariance (G n k)) = withinRunEvidenceVariance M := by
    funext n k p
    exact prefixEvidenceVariance_eq_grid (empiricalGridResponse M n k) p
  rw [← he]
  exact stoppedVariance_prefix_consistent_of_error M F hδ ht heq hm
    (empiricalGridResponse_locallyBounded M t) hfit ε hε

/-- A sufficient local response-accuracy criterion for studentizing the
exact completed total. The fixed-time route in `EvidenceWithinRunConsistency`
gives the pivot directly for the concrete estimator. -/
theorem withinRunReportedEvidence_pivot_of_accuracy (M : Model d) (F : Tests M m l)
    {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) (heq : remainderCentre M t = δ * deadCentre M t)
    (hfit : WithinRunResponseAccurate M t) :
    TendstoInDistribution (fun n ω => (stoppedTotal M hδ n ω - M.evidence) /
      withinRunReportedStandardError M δ n ω) atTop id (runLaw M.toSamplerData) (gaussianReal 0 1) := by
  have hv : withinRunEvidenceVariance M = (fun n k => prefixGridVariance (empiricalGridResponse M n k)) := rfl
  simpa only [withinRunReportedStandardError, hv,
    div_div_eq_mul_div, mul_comm (Real.sqrt _)] using
      stoppedEvidence_gridResponse_pivot_of_error M F hδ ht heq
        (measurable_empiricalGridResponse M) (empiricalGridResponse_locallyBounded M t) hfit

end NestedSampling
