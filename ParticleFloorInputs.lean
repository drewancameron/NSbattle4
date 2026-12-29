module

public import ParticleAdaptiveCutBound
public import ParticleAdaptiveCutoff

/-! # Fixed-horizon moment inputs on one adaptive row -/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory
namespace ParticleReview
variable {d : ℕ}

def AdaptiveRule.CutoffMoments {M : Model d} (S : AdaptiveRule M) (H : ℝ) : Prop :=
  ∀ p : ℕ, 0 < p → ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
    MemLp (S.scaledCurrentCutoffSup n H) p (runLaw M.toSamplerData n) ∧
    lpNorm (S.scaledCurrentCutoffSup n H) p (runLaw M.toSamplerData n) ≤ C

def AdaptiveRule.RecordCutMoments {M : Model d} (S : AdaptiveRule M) (H : ℝ) : Prop :=
  ∀ {a : ℕ} (F : Fin a → RecordCutTest d) (i : Fin a) (p : ℕ), 0 < p →
    ∃ C : ℝ, ∀ n,
      let X := supError H (fun ω t => S.recordCutValue F n ω t i)
      MemLp X p (runLaw M.toSamplerData n) ∧ lpNorm X p (runLaw M.toSamplerData n) ≤ C

end ParticleReview
