module

public import RefreshSchedule
import Mathlib.Probability.Kernel.Representation
import Mathlib.Topology.Order.ProjIcc

/-! # Realizing Markov refreshment moves on the original attempt space

The uniform coordinate of each attempt suffices for an arbitrary Borel
Markov move. The first coordinate remains available for explicit draws.
The representation is noncomputable and recovers the kernel at every seed. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped unitInterval
namespace NestedSampling
variable {d : ℕ}

private theorem map_unitDraw_projIcc :
    unitDraw.map (projIcc (0 : ℝ) 1 zero_le_one) = (volume : Measure I) := by
  have hu : unitDraw = (volume : Measure I).map (Subtype.val : I → ℝ) := by
    rw [unitInterval.measurePreserving_coe.map_eq]
    exact Measure.restrict_congr_set Ioo_ae_eq_Icc
  rw [hu, Measure.map_map continuous_projIcc.measurable measurable_subtype_coe,
    show (projIcc (0 : ℝ) 1 zero_le_one) ∘ (Subtype.val : I → ℝ) = id from
      funext (projIcc_val zero_le_one), Measure.map_id]

/-- A jointly measurable realization of a Markov transition using only the
uniform coordinate of the sampler's existing attempt noise. -/
theorem exists_refreshDraw (M : Model d) (R : Kernel (Point d) (Point d)) [IsMarkovKernel R] :
    ∃ g : Point d → Point d × ℝ → Point d, Measurable (Function.uncurry g) ∧
      ∀ x, (M.toSamplerData.proposal.prod unitDraw).map (g x) = R x := by
  obtain ⟨f,hf,hR⟩ := R.exists_measurable_map_eq_unitInterval
  let u : Point d × ℝ → I := projIcc 0 1 zero_le_one ∘ Prod.snd
  have hm : Measurable u := continuous_projIcc.measurable.comp measurable_snd
  have hu : (M.toSamplerData.proposal.prod unitDraw).map u = volume := by
    unfold u; rw [← Measure.map_map continuous_projIcc.measurable measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul, map_unitDraw_projIcc]
  refine ⟨fun x => f x ∘ u, hf.comp (measurable_fst.prodMk (hm.comp measurable_snd)), ?_⟩
  intro x
  dsimp only; rw [← Measure.map_map hf.of_uncurry_left hm, hu, hR]

namespace RefreshSchedule

variable (M : Model d) (K : Fin M.T → Kernel (Point d) (Point d)) (hK : ∀ i, IsMarkovKernel (K i))

/-- An arbitrary deterministic list of Markov moves on the original row law.
No assumptions of reversibility or absolute continuity are needed to draw it. -/
def ofKernels : RefreshSchedule M where
  kernel := K
  markov := hK
  draw i := (@exists_refreshDraw d M (K i) (hK i)).choose
  measurable_draw i := (@exists_refreshDraw d M (K i) (hK i)).choose_spec.1
  law i := (@exists_refreshDraw d M (K i) (hK i)).choose_spec.2

@[simp] theorem moves_ofKernels : (ofKernels M K hK).moves = List.ofFn K := rfl

@[simp] theorem reversible_ofKernels :
    (ofKernels M K hK).Reversible ↔ ∀ i, (K i).IsReversible M.prior := Iff.rfl

end RefreshSchedule
end NestedSampling
