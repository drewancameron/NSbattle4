module

public import RefreshRandomWalkBalance
public import EvidenceCovarianceRegular
public import RefreshBalance
public import RefreshRegularity
public import RefreshWalk

/-! # Deterministic Gaussian scales and one-step bounds on the live set

The increments have covariance σ² exp(-2s/d) I. The minorization below
refers to one censored move, with the original seed retained on rejection. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview
variable {d : ℕ}

def scaleNormal (d : ℕ) (σ s : ℝ) : Measure (Point d) :=
  (stdGaussian (Point d)).map (fun z => (σ * Real.exp (-s / (d : ℝ))) • z)

instance scaleNormal_probability (d : ℕ) (σ s : ℝ) :
    IsProbabilityMeasure (scaleNormal d σ s) := by
  unfold scaleNormal
  refine (Measure.isProbabilityMeasure_map_iff ?_).mpr inferInstance
  exact (show Measurable (fun z : Point d => (σ * Real.exp (-s / (d : ℝ))) • z) by fun_prop).aemeasurable

def scaleKernel (M : Model d) (σ s : ℝ) : Kernel (Point d) (Point d) :=
  randomWalkKernel M (scaleNormal d σ s)

instance scaleKernel_markov (M : Model d) (σ s : ℝ) : IsMarkovKernel (scaleKernel M σ s) := by
  unfold scaleKernel
  infer_instance

open EvidenceBounds

def ScaleMinorizes (M : Model d) (s : ℝ) (R : Kernel (Point d) (Point d)) (ε : ℝ) : Prop :=
  ∀ f : Point d → ℝ, BB f → (∀ y, 0 ≤ f y) → ∀ x, M.mass x < r s →
    ε * fluidLiveMean M s f ≤ refreshStep M R (r s) f x

end ParticleReview
