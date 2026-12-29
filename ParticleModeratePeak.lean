module

public import ParticleModeratePeakAssemblyRate
public import ParticleModeratePeakPrefix

/-! # Root-population errors for marks near the peak

For each unit mark the supremum over all completed events is bounded
in probability at the square-root mass scale with a population mesh
correction. The constants are uniform over deterministic marks and cuts. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ}

theorem gaussian_small_cut_endpoint (M : Model d) (η : ℝ) (hη : 0 < η) :
    ∃ B b : ℝ, 0 < B ∧ 0 < b ∧ ∀ᶠ n in atTop, ∀ a ∈ Ioc (0:ℝ) b,
      SmallCutBound M n a (B * (sqrt a + 1 / sqrt (population n))) η :=
  Peak.endpoint M (Peak.prefix_bound M) η hη

end ParticleReview.Shrinking
