module

public import RankLift

/-! # Detailed balance and the strict mass test on the target

The target transition at every encoded seed is the image of the original
transition. The prior also pushes forward, so each factor of a reversible
schedule gives a reversible target move. No section of the encoding is needed.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace NestedSampling.RankPresentation
variable {d : ℕ} {M : Model d} {S : RefreshSchedule M} {E : Type*}
  [MeasurableSpace E] (P : RankPresentation S E)
  {π : Measure E} {L : E → ℝ} {K : Fin M.T → Kernel E E}

/-- An attempted destination is drawn from a probability measure at every
target seed, including seeds outside the image of the encoding. -/
theorem realizes_markov (h : P.Realizes π L K) (i : Fin M.T) :
    IsMarkovKernel (K i) := by
  constructor
  intro y
  rw [← h.2.2 i y]
  exact (Measure.isProbabilityMeasure_map_iff
    (P.measurable_draw i).of_uncurry_left.aemeasurable).mpr inferInstance

/-- Exact law before the strict cut at an encoded seed. -/
theorem realizes_kernel_map (h : P.Realizes π L K) (i : Fin M.T) (x : Point d) :
    (S.kernel i x).map P.encode = K i (P.encode x) := by
  rw [← h.2.2 i (P.encode x), ← S.law,
    Measure.map_map P.measurable_encode (S.measurable_draw i).of_uncurry_left]
  exact congrArg (fun f => (M.toSamplerData.proposal.prod unitDraw).map f)
    (funext fun w => (P.intertwine i x w).symm)

/-- Reversibility descends through a rank presentation. The Markov property
can also be inferred from the law of the attempted destinations. -/
theorem realizes_reversible (hrev : S.Reversible) (h : P.Realizes π L K)
    (_hK : ∀ i, IsMarkovKernel (K i) := P.realizes_markov h) (i : Fin M.T) :
    (K i).IsReversible π := by
  intro A B hA hB
  have he (x : Point d) {U : Set E} (hU : MeasurableSet U) :
      K i (P.encode x) U = S.kernel i x (P.encode ⁻¹' U) := by
    rw [← P.realizes_kernel_map h, Measure.map_apply P.measurable_encode hU]
  rw [← h.1, prior, setLIntegral_map hA ((K i).measurable_coe hB) P.measurable_encode,
    setLIntegral_map hB ((K i).measurable_coe hA) P.measurable_encode]
  simp only [fun x => he x hA, fun x => he x hB]
  exact hrev i (hA.preimage P.measurable_encode) (hB.preimage P.measurable_encode)

/-- The target mass is computed from the target prior and likelihood. A draw
on the deleted level fails the strict test and the current seed is retained. -/
theorem step_mass_encode (i : Fin M.T) (z x : Point d) (w : Point d × ℝ) :
    P.step i (P.likelihood (P.encode z)) (P.encode x) w =
      if P.mass (P.draw i (P.encode x) w) < P.mass (P.encode z)
      then P.draw i (P.encode x) w else P.encode x := by
  simp only [step, P.intertwine, P.mass_encode, P.order]

end NestedSampling.RankPresentation
