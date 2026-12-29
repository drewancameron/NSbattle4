module

public import ParticleBandEvents
public import ParticleBandTransfer
import CutoffDynamics

/-! # Live absence for a target between two rank levels

For a target in the half-open rank interval [a,b), the union of strict
clearance and historical avoidance gives a lower bound at a and an
upper bound at b. The intersection probabilities are retained, so
these bounds do not require independence. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

/-- Strict clearance of the lower endpoint excludes every target label
from the terminal live cloud. -/
theorem band_thin_lower (δ : ℕ → ℝ) (n : ℕ) (D : Set (Point d)) (a : ℝ)
    (hD : MeasurableSet D) (ha : ∀ y ∈ D, a ≤ M.mass y) :
    (runLaw M.toSamplerData n).real {ω | currentMass M n ω
      (stopIndex M.toSamplerData n ω (δ n)) < a} + bandAvoid M δ n D -
      (runLaw M.toSamplerData n).real
        ({ω | currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)) < a} ∩
         {ω | ω ∈ occupancyMissed M D n (stopIndex M.toSamplerData n ω (δ n))}) ≤
      bandAbsent M δ n D := by
  rw [bandAvoid,← measureReal_union_add_inter (measurableSet_occupancyMissed_stop M hD n (δ n)),
    add_sub_cancel_right]
  refine measureReal_mono ?_
  rintro ω (hq|hz)
  · exact fun i hi => (ha _ hi).not_gt ((mass_live_le_currentMass M n ω _ i).trans_lt hq)
  exact hz _ le_rfl

/-- If the upper endpoint is still reached, any earlier visit to the
strictly lower target persists, including on a tie at that endpoint. -/
theorem band_thin_upper (δ : ℕ → ℝ) (n : ℕ) (D : Set (Point d)) (b : ℝ)
    (hD : MeasurableSet D) (hb : ∀ y ∈ D, M.mass y < b) :
    bandAbsent M δ n D ≤
      (runLaw M.toSamplerData n).real {ω | currentMass M n ω
        (stopIndex M.toSamplerData n ω (δ n)) < b} + bandAvoid M δ n D -
      (runLaw M.toSamplerData n).real
        ({ω | currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)) < b} ∩
         {ω | ω ∈ occupancyMissed M D n (stopIndex M.toSamplerData n ω (δ n))}) := by
  rw [bandAvoid,← measureReal_union_add_inter (measurableSet_occupancyMissed_stop M hD n (δ n)),
    add_sub_cancel_right]
  refine measureReal_mono ?_
  intro ω hm
  exact or_iff_not_imp_left.mpr fun hq => band_missed_of_live M hb (le_of_not_gt hq) hm

end ParticleReview.Shrinking
