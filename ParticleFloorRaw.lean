module

public import ParticleFloorRemove
public import ParticleFloorSource

/-! # Raw survivor covariance tuning at fixed horizons

No spectral assumption on the empirical covariance is made. The integer
moment order is fixed before taking the supremum over row sizes. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
namespace ParticleReview
variable {d : ℕ} (M : Model d) {κ H : ℝ}

theorem floor_estimates (κ : ℝ) (hH : 0 ≤ H) : FloorEstimates M κ H :=
  fun m hm p hp => (floorRule M κ m).floorFamilyBounds hm (floorRule_floor M κ m) hH p hp

/-- The two runs agree through the fractional birth except on a set of
probability O(N⁻ᴰ) for every D with the same floor. -/
theorem raw_floor_agreement_rate (hκ : 0 < κ) (hH : 0 ≤ H) :
    ∃ m : ℝ, 0 < m ∧ ∀ D : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      (runLaw M.toSamplerData n).real
        {ω | ¬ (rawRule M κ).PrefixAgreement (floorRule M κ m) ω (completed n H)} ≤
          C / population n ^ D := by
  obtain ⟨m,hm,h⟩ := floor_failure_rate M hκ hH (floor_estimates M κ hH)
  refine ⟨m,hm,fun D => ?_⟩
  obtain ⟨C,hC,ht⟩ := h D
  refine ⟨C,hC,fun n => (measureReal_mono ?_).trans (ht n)⟩
  intro ω hω
  exact Classical.byContradiction fun he => hω (floorRule_agreement M hm H ω he)

theorem raw_cutoff_moments (hκ : 0 < κ) (hH : 0 ≤ H) :
    (rawRule M κ).CutoffMoments H :=
  (raw_floor_removal M hκ hH (floor_estimates M κ hH)).1

theorem raw_recordCut_moments (hκ : 0 < κ) (hH : 0 ≤ H) :
    (rawRule M κ).RecordCutMoments H :=
  (raw_floor_removal M hκ hH (floor_estimates M κ hH)).2

end ParticleReview
