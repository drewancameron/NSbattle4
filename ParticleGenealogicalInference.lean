module

public import ParticleGenealogy
public import ParticleReportMatrix
public import ParticleThresholdPivot

/-! # G2. Fitting the covariance and studentizing threshold reports

The threshold list can include all four kinds of reports at different levels.
Each observation and each fitted coefficient uses the same run with the same
cap. The fit estimates a root-population covariance. On the original scale
one divides the variance by the population.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology NestedSampling
open scoped Matrix.Norms.Elementwise
namespace ParticleReview
variable {d p : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ}

/-- Symmetry is pathwise. The full corrected matrix need not be a Gram
matrix, whereas the conditional-mean submatrix always is one. -/
theorem fittedThresholdCov_symmetric (Q : Fin p → Report d H) (n : ℕ)
    (ω : Noise M.toSamplerData n) : (fittedThresholdCov S Q n ω).IsSymm := by
  apply Matrix.ext
  intro i j
  rw [Matrix.transpose_apply]
  simp only [fittedThresholdCov]
  rw [familyCovarianceFit_comm S n ω (hitTime S H (Q j).time n ω) (fun _ => 1) _ (fun _ => 1),
    familyCovarianceFit_comm S n ω (hitTime S H (Q j).time n ω) (fun _ => 1) _ (Q i).mark,
    familyCovarianceFit_comm S n ω (hitTime S H (Q j).time n ω) (Q j).mark _ (fun _ => 1),
    familyCovarianceFit_comm S n ω (hitTime S H (Q j).time n ω) (Q j).mark _ (Q i).mark]
  ring

/-- Simultaneous consistency in the maximum entry norm, both for the
Gaussian covariance and for the actual scaled covariance on each row. -/
theorem fittedThresholdCov_matrix (hrev : S.Reversible) (Q : Fin p → Report d H)
    (hQ : ∀ i, ∃ b, (Q i).kind = .threshold b) :
    RowL2 M (fun n ω => ‖fittedThresholdCov S Q n ω - reportCov S Q‖) ∧
    RowL2 M (fun n ω => ‖fittedThresholdCov S Q n ω - population n • actualReportCov S Q n‖) :=
  reportCov_matrix_limit S hrev Q (C := fittedThresholdCov S Q)
    (measurable_fittedThresholdCov_apply S Q)
    (fittedThresholdCov_limit S hrev (markedGramLLN S hrev) Q hQ)

/-- G2 on the original row laws. Repeated coordinates and singular limiting
covariance are allowed. Strict positivity is required only for the selected
contrast's variance ratio and standard-normal limit. -/
theorem genealogicalInference (hrev : S.Reversible) (hH : 0 ≤ H) (Q : Fin p → Report d H)
    (hQ : ∀ i, ∃ b, (Q i).kind = .threshold b) :
    let C := fittedThresholdCov S Q
    (reportCov S Q).PosSemidef ∧
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun i => reportValue S (Q i) n ω))
      atTop id (runLaw M.toSamplerData) (multivariateGaussian 0 (reportCov S Q)) ∧
    RowL2 M (fun n ω => ‖C n ω - reportCov S Q‖) ∧
    RowL2 M (fun n ω => ‖C n ω - population n • actualReportCov S Q n‖) ∧
    ∀ a : Fin p → ℝ, 0 < posteriorContrastVariance a (reportCov S Q) →
      PosteriorConsistent M (fun n ω => (posteriorContrastVariance a (C n ω) / population n) /
        variance (reportContrast S Q a n) (runLaw M.toSamplerData n)) 1 ∧
      TendstoInDistribution (reportPivot S Q a C) atTop id (runLaw M.toSamplerData)
        (gaussianReal 0 1) := by
  obtain ⟨hs,hc,_⟩ := jointCLT S hrev hH Q
  obtain ⟨hl,hr⟩ := fittedThresholdCov_matrix S hrev Q hQ
  exact ⟨hs,hc,hl,hr,fun a ha => ⟨fittedThresholdContrast_ratio S hrev Q hQ a ha,
    fittedThresholdPivot_standardNormal S hrev hH Q hQ a ha⟩⟩

end ParticleReview
