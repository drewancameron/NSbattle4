module

public import RefreshPrediction

/-! # Primitive draws for an ordered list of refreshment kernels

The original product probability space supplies one independent pair per
attempt. A kernel can use just the uniform coordinate. Keeping the other
coordinate allows the Gaussian schedule to recover the original run pathwise. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace NestedSampling
variable {d : ℕ}

/-- The distributional identity is required at every seed, including seeds
on the boundary of a strict cut. The draw precedes the destination test. -/
structure RefreshSchedule (M : Model d) where
  kernel : Fin M.T → Kernel (Point d) (Point d)
  markov : ∀ i, IsMarkovKernel (kernel i)
  draw : Fin M.T → Point d → Point d × ℝ → Point d
  measurable_draw : ∀ i, Measurable (Function.uncurry (draw i))
  law : ∀ i x, (M.toSamplerData.proposal.prod unitDraw).map (draw i x) = kernel i x

namespace RefreshSchedule
variable {M : Model d} (S : RefreshSchedule M)

def moves : List (Kernel (Point d) (Point d)) := List.ofFn S.kernel

theorem markov_moves : ∀ R ∈ S.moves, IsMarkovKernel R := by
  intro R hR
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hR
  exact S.markov i

theorem length_moves : S.moves.length = M.T := List.length_ofFn

def Reversible : Prop := ∀ i, (S.kernel i).IsReversible M.prior

theorem reversible_moves (h : S.Reversible) : ∀ R ∈ S.moves, R.IsReversible M.prior := by
  intro R hR
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hR
  exact h i

end RefreshSchedule
end NestedSampling
