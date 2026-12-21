module

public import ParticleG4Moments
public import ParticleFamilyWeighted

/-! # G4. Weighted cut discrepancy uniform in the reset index -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

theorem reset_weighted_rate (hrev : S.Reversible) {H B : ℝ} (hH : 0 ≤ H) (hB : 0 ≤ B) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ n b (s : ℝ), s ∈ Icc 0 H →
      ∀ X : Noise M.toSamplerData n → ℝ, Measurable X →
      (∀ ω, ∃ W E : Label n → ℝ,
        X ω = (∑ a, W a * E a) / population n ∧
        (∀ a, |W a| ≤ B * resetRecordCount S n b (completed n H) a ω) ∧
        (∀ a, |E a| ≤ 3 * B * resetRecordCount S n b (completed n H) a ω) ∧
        (∑ a, |E a|) / population n ≤ B * (|1 - S.recordMean n ω (completed n s)
          (cutTest M (r s) (fun _ => 1))| + 2/population n)) →
      Integrable X (runLaw M.toSamplerData n) ∧
      (∫ ω, |X ω| ∂runLaw M.toSamplerData n) ≤ R/Real.sqrt (Real.sqrt (population n)) := by
  obtain ⟨R,hR,hr⟩ := weighted_rate_of_moment S hrev hH hB
  refine ⟨R,hR,?_⟩
  intro n b
  obtain ⟨hi,hm⟩ := resetRecordCount_average_moments S hH 3 n b
  exact hr n (resetRecordCount S n b (completed n H))
    (fun a ω => zero_le_one.trans (resetRecordCount_bounds S n b _ a ω).1) hi hm

end ParticleReview
