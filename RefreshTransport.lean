module

public import RefreshDraw

/-! # Transport of an ordered refreshment schedule through a measurable equivalence

Pull each target kernel back to the original model before realizing its draw.
Detailed balance transfers under the same change of variables in both coordinates.
The proposal identity holds pointwise in the target seed. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace NestedSampling
variable {E : Type*} [MeasurableSpace E] {d : ℕ} (M : Model d) (e : Point d ≃ᵐ E)
  (K : Fin M.T → Kernel E E) (hK : ∀ i, IsMarkovKernel (K i))

/-- Realize a fixed list of target transitions on the original row noise. -/
def transportSchedule : RefreshSchedule M :=
  RefreshSchedule.ofKernels M (fun i => ((K i).comap e e.measurable).map e.symm)
    (fun i => by
      have := hK i
      exact Kernel.IsMarkovKernel.map _ e.symm.measurable)

/-- Reversibility for the transported prior gives detailed balance in the original
coordinates. No reference measure or density on the target space is needed. -/
theorem transportSchedule_reversible
    (hrev : ∀ i, (K i).IsReversible (M.prior.map e)) :
    (transportSchedule M e K hK).Reversible := by
  intro i A B hA hB
  have ha := hA.preimage e.symm.measurable
  have hb := hB.preimage e.symm.measurable
  have he (s : Set (Point d)) : e ⁻¹' (e.symm ⁻¹' s) = s := e.symm.symm_preimage_preimage s
  have h := hrev i ha hb
  rw [setLIntegral_map ha ((K i).measurable_coe hb) e.measurable,
    setLIntegral_map hb ((K i).measurable_coe ha) e.measurable,
    he, he] at h
  simp only [transportSchedule, RefreshSchedule.ofKernels,
    Kernel.map_apply' _ e.symm.measurable _ hA, Kernel.map_apply' _ e.symm.measurable _ hB,
    Kernel.comap_apply']
  exact h

/-- The attempted destination has exactly the requested law at every target
seed, before any strict-cut rejection. -/
theorem transportSchedule_law (i : Fin M.T) (x : E) :
    (M.toSamplerData.proposal.prod unitDraw).map
      (fun w => e ((transportSchedule M e K hK).draw i (e.symm x) w)) = K i x := by
  let S := transportSchedule M e K hK
  change (M.toSamplerData.proposal.prod unitDraw).map (e ∘ S.draw i (e.symm x)) = _
  rw [← Measure.map_map e.measurable (S.measurable_draw i).of_uncurry_left, S.law]
  change (((K i).comap e e.measurable).map e.symm (e.symm x)).map e = _
  rw [Kernel.map_apply _ e.symm.measurable, Kernel.comap_apply, e.apply_symm_apply,
    Measure.map_map e.measurable e.symm.measurable,
    show e ∘ e.symm = id from funext e.apply_symm_apply, Measure.map_id]

end NestedSampling
