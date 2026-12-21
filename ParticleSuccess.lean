module

public import ParticleHitComparison

/-! # One observable success flag for a whole interval of thresholds -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- Success includes first clearance at the last allowed event. -/
def hitSuccess (H b : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) : Bool :=
  decide (S.currentMass n ω (completed n H) < r b)

theorem hitSuccess_iff (H b : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    hitSuccess S H b n ω = true ↔ ∃ j ≤ completed n H, S.currentMass n ω j < r b := by
  rw [hitSuccess, decide_eq_true_iff]
  exact ⟨fun h => ⟨_, le_rfl, h⟩,fun ⟨_,hj,h⟩ => (S.antitone_currentMass n ω hj).trans_lt h⟩

theorem measurable_hitSuccess (H b : ℝ) (n : ℕ) : Measurable (hitSuccess S H b n) := by
  classical
  have he : hitSuccess S H b n = fun ω =>
      if S.currentMass n ω (completed n H) < r b then true else false := by
    funext ω
    simp [hitSuccess]
  rw [he]
  exact Measurable.ite (measurable_hit_success S H b n) measurable_const measurable_const

theorem hit_failure_set {B : ℝ} (hB : 0 ≤ B) (H : ℝ) (n : ℕ) :
    {ω | ∃ b ∈ Icc 0 B, hitSuccess S H b n ω = false} =
      {ω | r B ≤ S.currentMass n ω (completed n H)} := by
  ext ω
  simp only [mem_ofPred_eq, hitSuccess, decide_eq_false_iff_not, not_lt]
  exact ⟨fun ⟨_,hb,h⟩ => (Real.exp_le_exp.mpr (neg_le_neg hb.2)).trans h,
    fun h => ⟨B,⟨hB,le_rfl⟩,h⟩⟩

/-- All levels, even when selected on the same run, clear simultaneously
except on an event of probability at most C / N^(p/2). -/
theorem simultaneous_failure_bound (hrev : S.Reversible) {B H : ℝ} (hB : 0 ≤ B) (hH : B < H)
    (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      (runLaw M.toSamplerData n).real {ω | ∃ b ∈ Icc 0 B, hitSuccess S H b n ω = false} ≤
        C / Real.sqrt (population n)^p := by
  simp_rw [hit_failure_set S hB]
  exact hit_failure_bound S hrev hB hH p hp

end ParticleReview
