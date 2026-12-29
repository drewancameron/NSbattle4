module

public import ParticlePlateauSimulatorRow
public import ParticlePlateauSimulator

/-! # An explicit transition draw on the original attempt space

The second component of each attempt supplies the uniform. The proposal
ignores the incoming auxiliary variable. A rejected proposal still retains
the full incoming pair under the strict step of the presentation. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Set
namespace ParticleReview.Plateau.Weights
variable {m d : ℕ}

namespace Transition
variable {w : Weights m} (t : w.Transition)

/-- Only the second primitive input is needed, even for a nontrivial row. -/
def draw (x : Fin m × U) (e : Point d × ℝ) : Fin m × U := t.sampleRow x.1 e.2

theorem measurable_draw : Measurable (Function.uncurry (t.draw (d := d))) := by
  have hs : Measurable (Function.uncurry t.sampleRow) :=
    measurable_from_prod_countable_right (f := Function.uncurry t.sampleRow)
      (fun i => t.measurable_sampleRow i)
  let F : (Fin m × U) × (Point d × ℝ) → Fin m × ℝ := fun p => (p.1.1,p.2.2)
  have hF : Measurable F := measurable_fst.fst.prodMk measurable_snd.snd
  change Measurable (Function.uncurry t.sampleRow ∘ F)
  exact hs.comp hF

theorem map_draw (M : Model d) (x : Fin m × U) :
    (M.toSamplerData.proposal.prod unitDraw).map (t.draw x) = t.kernel x := by
  change (M.toSamplerData.proposal.prod unitDraw).map (t.sampleRow x.1 ∘ Prod.snd) = _
  rw [← Measure.map_map (t.measurable_sampleRow _) measurable_snd, Measure.map_snd_prod,
    measure_univ, one_smul, t.map_sampleRow, t.kernel_apply]

end Transition

/-- A concrete realization of all attempts, including reducible transitions. -/
theorem exists_rowSimulator (w : Weights m) (M : Model d) (T : Fin M.T → w.Transition) :
    ∃ (S : RefreshSchedule M) (P : RankPresentation S (Fin m × U)),
      P.encode = w.decode ∘ M.mass ∧
      P.Realizes w.prior w.comparison (fun i => (T i).kernel) ∧
      P.draw = fun i => (T i).draw :=
  w.exists_simulator M T (fun i => (T i).draw) (fun i => (T i).measurable_draw)
    (fun i => (T i).map_draw M)

end ParticleReview.Plateau.Weights
