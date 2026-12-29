module

public import ParticleAdaptiveLocalDrift
public import ParticleAdaptiveRecordCLT
public import ParticleAdaptiveBackwardScale

/-! # Common Gaussian record paths for survivor fitting and the oracle

Each limit is taken on the rule's own row. The comparison and the covariance
use the same ordered deterministic response. Equality of all finite evaluation
laws identifies a single probability measure on continuous vector paths. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set NestedSampling
open scoped Topology
namespace ParticleReview
variable {d a : ℕ} {M : Model d} {c C H : ℝ}

namespace AdaptiveRule
variable (S : AdaptiveRule M) (κ : ℝ) (hc : 0 < c) (hcC : c ≤ C)
    (hS : S = clippedRule M c C κ ∨ S = oracleRule M c C κ)
include hS hc hcC

private theorem gaussian_inputs (hH : 0 ≤ H) :
    ∃ _ : S.Envelope H, S.Selects (clippedFamily M hc hcC hH) H := by
  rcases hS with rfl | rfl
  · exact ⟨clippedEnvelope M hc hcC κ hH, clippedSelects M hc hcC κ hH⟩
  · exact ⟨oracleEnvelope M hc hcC κ hH, oracleSelects M hc hcC κ hH⟩

/-- G4.60. The supremum over the closed time interval is inside the row norm.
Only the primitive of the local error is asserted to vanish uniformly. -/
theorem integratedRecordResidual_tendsto_of_borel {t : ℝ} (ht : t ∈ Icc 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    Tendsto (fun n => lpNorm (supError t (fun ω v => S.integratedRecordResidual c C κ H n ω v f))
      2 (runLaw M.toSamplerData n)) atTop (𝓝 0) ∧
    Tendsto (fun n => lpNorm (fun ω => S.integratedRecordResidual c C κ H n ω t f) 2
      (runLaw M.toSamplerData n)) atTop (𝓝 0) := by
  have hH := ht.1.trans ht.2
  obtain ⟨E,hsel⟩ := S.gaussian_inputs κ hc hcC hS hH
  exact S.integratedRecordResidual_tendsto_of_local c C κ _ E hsel ht hf hb
    (S.localDriftConvergence_of_borel κ hc hcC hS hH hf hb)

/-- G4.65. Compare the centered record with the completed backward field
at each deterministic terminal time. -/
theorem recordComparisonError_tendsto_of_borel {t : ℝ} (ht : t ∈ Icc 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    Tendsto (fun n => lpNorm (fun ω => S.recordComparisonError c C κ n ω t f) 2
      (runLaw M.toSamplerData n)) atTop (𝓝 0) := by
  have hH := ht.1.trans ht.2
  obtain ⟨E,hsel⟩ := S.gaussian_inputs κ hc hcC hS hH
  exact S.recordComparisonError_tendsto_of_local c C κ _ E hsel
    (S.localDriftConvergence_of_borel κ hc hcC hS hH) ht hf hb

/-- G4.66–67. Different coordinates may repeat a time, a test, or both. -/
theorem centeredRecord_vector_clt_of_borel (hH : 0 ≤ H)
    (t : Fin a → ClockInterval H) (f : Fin a → Point d → ℝ)
    (hf : ∀ i, Measurable (f i)) (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun i =>
      S.centeredRecord n ω (t i) (f i))) atTop id (runLaw M.toSamplerData)
      (multivariateGaussian 0 (oracleXiCovMatrix M c C κ t f)) := by
  obtain ⟨E,hsel⟩ := S.gaussian_inputs κ hc hcC hS hH
  exact S.centeredRecord_vector_clt_of_local c C κ _ E hsel
    (S.localDriftConvergence_of_borel κ hc hcC hS hH) hH t f hf bf

/-- G4.68 on either physical row. -/
theorem fixedRecordPath_clt_of_borel (hH : 0 ≤ H)
    (f : Fin a → Point d → ℝ) (hf : ∀ i, Measurable (f i))
    (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      TendstoInDistribution (fun n ω => ContinuousMap.pi (fun i =>
        S.fixedRecordPath n hH (hf i) (bf i) ω)) atTop id (runLaw M.toSamplerData) Q.toMeasure ∧
      ∀ (p : ℕ) (t : Fin p → ClockInterval H) (i : Fin p → Fin a),
        (Q.map (pathEvaluation t i)).toMeasure =
          multivariateGaussian 0 (oracleXiCovMatrix M c C κ t (f ∘ i)) := by
  obtain ⟨E,hsel⟩ := S.gaussian_inputs κ hc hcC hS hH
  exact S.fixedRecordPath_clt_of_local c C κ _ E hsel
    (S.localDriftConvergence_of_borel κ hc hcC hS hH) hH f hf bf

end AdaptiveRule

/-- Target A for fixed bounded Borel records. Both interpolated historical
records converge separately in the uniform topology, with the very same
centered Gaussian law. The two algorithms use their respective clouds. -/
theorem commonGaussianRecordPathLaw (M : Model d) (hc : 0 < c) (hcC : c ≤ C) (κ : ℝ)
    (hH : 0 ≤ H) (f : Fin a → Point d → ℝ) (hf : ∀ i, Measurable (f i))
    (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      TendstoInDistribution (fun n ω => ContinuousMap.pi (fun i =>
        (clippedRule M c C κ).fixedRecordPath n hH (hf i) (bf i) ω))
        atTop id (runLaw M.toSamplerData) Q.toMeasure ∧
      TendstoInDistribution (fun n ω => ContinuousMap.pi (fun i =>
        (oracleRule M c C κ).fixedRecordPath n hH (hf i) (bf i) ω))
        atTop id (runLaw M.toSamplerData) Q.toMeasure ∧
      ∀ (p : ℕ) (t : Fin p → ClockInterval H) (i : Fin p → Fin a),
        (Q.map (pathEvaluation t i)).toMeasure =
          multivariateGaussian 0 (oracleXiCovMatrix M c C κ t (f ∘ i)) := by
  obtain ⟨Q,hQ,eQ⟩ := (clippedRule M c C κ).fixedRecordPath_clt_of_borel
    κ hc hcC (.inl rfl) hH f hf bf
  obtain ⟨R,hR,eR⟩ := (oracleRule M c C κ).fixedRecordPath_clt_of_borel
    κ hc hcC (.inr rfl) hH f hf bf
  have he : R = Q := fixedPathLaw_ext hH fun p t i =>
    Subtype.ext ((eR p t i).trans (eQ p t i).symm)
  exact ⟨Q,hQ,he ▸ hR,eQ⟩

end ParticleReview
