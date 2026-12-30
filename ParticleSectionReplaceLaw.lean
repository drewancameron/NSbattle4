module

public import ParticleSectionSmallTests
public import ParticleSectionSparseStrip

/-! # Replacing the realised strict cut in two centred records

The probability is evaluated at each deterministic choice of the event,
cut and unit mark. There is one population threshold for all these choices.
The fresh order in the event can select any of the tied labels.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set Filter Topology
open Real (sqrt)
namespace ParticleReview.Growing
open Pool

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]

def ReplaceCut (π : Measure X) (μ : Measure Ω) (D : Kernel X W) (Q : Kernel W X)
    [IsMarkovKernel D] [IsMarkovKernel Q] (z : X → ℝ) (F : ℝ → X → Ω → X)
    (H C ε : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ j ≤ NestedSampling.completed n H, ∀ b ∈ Icc (0:ℝ) 1,
    |b - radius n j| ≤ C / population n →
    ∀ f : X → ℝ, Measurable f → (∀ x, |f x| ≤ 1) →
    (directLaw π μ n).real {ζ |
      let t := Slice.past z F j ζ
      let a := cut z t.2 (ζ.2 j).1
      let R := fun g => recordSum z g t - fluid π z n j g
      ε * sqrt (population n) ≤ |R (maskedStep D Q z a f) - R (maskedStep D Q z b f)| ∨
      ε * sqrt (population n) ≤ |R (fun x => if z x < a then f x else 0) -
        R (fun x => if z x < b then f x else 0)|} ≤ 1 / population n ^ 2

end ParticleReview.Growing
