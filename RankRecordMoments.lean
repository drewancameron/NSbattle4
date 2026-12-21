module

public import RankNativeCLT

/-! # Uniform moment bounds for target records

Only the observable is bounded. The target space carries no metric or
reference measure and the target state itself needs no moment assumption. -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace NestedSampling.RankPresentation
variable {d : ℕ} {M : Model d} {S : RefreshSchedule M} {E : Type*}
  [MeasurableSpace E] (P : RankPresentation S E)

/-- The time supremum is taken on the entire closed interval before computing
its row norm. The constant is uniform in the test at a given envelope. -/
theorem targetRecord_sup_moment (hrev : S.Reversible) (p : ℕ) (hp : 0 < p)
    {H : ℝ} (hH : 0 ≤ H) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) {f : E → ℝ} (hf : Measurable f) {B : ℝ}
      (hb : ∀ y, |f y| ≤ B),
      let X := fun ζ => ‖P.targetRecordPath n hH hf ⟨B,hb⟩ ζ‖
      MemLp X p (P.targetLaw n) ∧ lpNorm X p (P.targetLaw n) ≤ K*B := by
  obtain ⟨K,hK,h⟩ := P.centeredRecord_sup_moment hrev p hp hH
  refine ⟨K,hK,fun n f hf B hb => ?_⟩
  let X := fun ζ => ‖P.targetRecordPath n hH hf ⟨B,hb⟩ ζ‖
  have hm : Measurable X := (P.measurable_targetRecordPath n hH hf ⟨B,hb⟩).norm
  have hi := P.measurePreserving_inputs n
  have he : X ∘ P.inputs n = supError H (fun ω t => P.centeredRecord n ω t f) := by
    funext ω
    simp only [X,Function.comp_apply, P.targetRecordPath_inputs, ContinuousMap.norm_eq_iSup_norm,
      Real.norm_eq_abs, P.fixedRecordPath_apply, supError]
  have e := eLpNorm_comp_measurePreserving (p := p) hm.aestronglyMeasurable hi
  rw [he] at e
  obtain ⟨hmem,hbnd⟩ := h n hf hb
  exact ⟨e.symm.trans_lt hmem,
    (congrArg ENNReal.toReal e.symm).trans_le hbnd⟩

end NestedSampling.RankPresentation
