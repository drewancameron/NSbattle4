module

public import ParticleMixLift
public import ParticleRandomRankKernel

/-! # Fresh tie coordinates in an adaptive mixture

Mixing the already augmented proposals redraws the tie coordinate
independently of the proposed state, even when the state is unchanged. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview

variable {E : Type*} [MeasurableSpace E]

theorem Mix.kernel_augment (p : Mix.Weight) (K : Bool → Kernel E E)
    (hK : ∀ b, IsMarkovKernel (K b)) :
    Mix.kernel p (fun b => RandomRank.augment (K b)) =
      RandomRank.augment (Mix.kernel p K) := by
  let := hK true
  let := hK false
  let := Mix.markov p K hK
  ext x : 1
  rw [Mix.kernel_apply, RandomRank.augment_apply, RandomRank.augment_apply,
    RandomRank.augment_apply, Mix.kernel_apply, Measure.add_prod, Measure.prod_smul_left,
    Measure.prod_smul_left]

theorem Menu.Lift.mixed_augmented_draw_law {d : ℕ} {M : Model d}
    {π : Measure E} {z : E × ℝ → ℝ} {K : Bool → Fin M.T → Kernel E E}
    (D : Menu.Lift M (π.prod unitDraw) z (fun b j => RandomRank.augment (K b j)))
    (hK : ∀ b j, IsMarkovKernel (K b j)) (p : Mix.Weight) (j : Fin M.T) (y : E × ℝ) :
    (M.toSamplerData.proposal.prod unitDraw).map ((D.mixed.presentation p).draw j y) =
      (Mix.kernel p (fun b => K b j) y.1).prod unitDraw := by
  let := Mix.markov p (fun b => K b j) (fun b => hK b j)
  rw [D.mixed.draw_law, Mix.kernel_augment p _ (fun b => hK b j), RandomRank.augment_apply]

end ParticleReview
