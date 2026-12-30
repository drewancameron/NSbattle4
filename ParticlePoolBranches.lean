module

public import ParticleMixLift

/-! # Redraw and identity branches for a conditional pool -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace ParticleReview.Pool

variable {X : Type} [MeasurableSpace X]

def branches (R : Kernel X X) (b : Bool) := if b then R else Kernel.id

theorem branches_markov (R : Kernel X X) [IsMarkovKernel R] (b : Bool) :
    IsMarkovKernel (branches R b) := by
  cases b <;> simp only [branches, Bool.false_eq_true, ↓reduceIte] <;> infer_instance

theorem branches_reversible {R : Kernel X X} {π : Measure X}
    (hR : R.IsReversible π) (b : Bool) : (branches R b).IsReversible π := by
  cases b
  · intro A B hA hB
    simp only [branches, Bool.false_eq_true, ↓reduceIte, Kernel.id_apply,
      Measure.dirac_apply' _ hA, Measure.dirac_apply' _ hB]
    rw [lintegral_indicator hB, lintegral_indicator hA, Measure.restrict_restrict hB,
      Measure.restrict_restrict hA, Set.inter_comm B A]
  · exact hR

end ParticleReview.Pool
