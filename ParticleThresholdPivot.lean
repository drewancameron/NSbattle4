module

public import ParticleThresholdFit
public import ParticleFamilyLimit
public import ParticleFamilyCentered
public import ParticleReportPivot

/-! # G2. Studentized contrasts at capped strict threshold hits

Reports may mix clearing times, survival probabilities, conditional means
and unnormalised marked masses. The fitted matrix uses the same seed forest
as the observations in the numerator. Only the chosen contrast must have
strictly positive limiting variance.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
namespace ParticleReview
variable {d p : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ}

theorem fittedThresholdCov_entry (hrev : S.Reversible) (Q : Fin p → Report d H)
    (hQ : ∀ i, ∃ b, (Q i).kind = .threshold b) (i j : Fin p) :
    PosteriorConsistent M (fun n ω => fittedThresholdCov S Q n ω i j) (reportCov S Q i j) :=
  ⟨fun n => measurable_fittedThresholdCov_apply S Q n i j,
    fittedThresholdCov_consistent S hrev (markedGramLLN S hrev) Q hQ i j⟩

/-- Fit divided by N, relative to the actual row variance of the contrast. -/
theorem fittedThresholdContrast_ratio (hrev : S.Reversible) (Q : Fin p → Report d H)
    (hQ : ∀ i, ∃ b, (Q i).kind = .threshold b)
    (a : Fin p → ℝ) (ha : 0 < posteriorContrastVariance a (reportCov S Q)) :
    PosteriorConsistent M (fun n ω =>
      (posteriorContrastVariance a (fittedThresholdCov S Q n ω) / population n) /
        variance (reportContrast S Q a n) (runLaw M.toSamplerData n)) 1 :=
  reportContrast_ratio S hrev Q (C := fittedThresholdCov S Q)
    (fittedThresholdCov_entry S hrev Q hQ) a ha

/-- The pivot uses the fitted standard deviation divided by √N as its
standard error. It is zero on nonpositive fits by `reportPivot_nonpositive`. -/
theorem fittedThresholdPivot_standardNormal (hrev : S.Reversible) (hH : 0 ≤ H)
    (Q : Fin p → Report d H) (hQ : ∀ i, ∃ b, (Q i).kind = .threshold b)
    (a : Fin p → ℝ) (ha : 0 < posteriorContrastVariance a (reportCov S Q)) :
    TendstoInDistribution (reportPivot S Q a (fittedThresholdCov S Q)) atTop id
      (runLaw M.toSamplerData) (gaussianReal 0 1) :=
  reportPivot_standardNormal S hrev hH Q (fittedThresholdCov_entry S hrev Q hQ) a ha

end ParticleReview
