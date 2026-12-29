module

public import RankKernels

/-! # The constrained walk depends only on the attempted kernels

The draw functions can differ pointwise. First compare the strict updates
at every seed. Split off one fresh attempt at a time in the finite product.
The level stays fixed for the entire walk, even at a boundary seed. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace NestedSampling.RankPresentation
variable {d : ℕ} {M : Model d} {S S' : RefreshSchedule M} {E : Type*}
  [MeasurableSpace E] (P : RankPresentation S E) (P' : RankPresentation S' E)
  {π : Measure E} {L : E → ℝ} {K : Fin M.T → Kernel E E}

theorem map_step_of_realizes (h : P.Realizes π L K) (level : ℝ) (i : Fin M.T) (x : E) :
    (M.toSamplerData.proposal.prod unitDraw).map (P.step i level x) =
      (K i x).map (fun y => if level < L y then y else x) := by
  have hL : Measurable L := h.2.1 ▸ P.measurable_likelihood
  have htest : Measurable (fun y => if level < L y then y else x) :=
    Measurable.ite (measurableSet_lt measurable_const hL) measurable_id measurable_const
  rw [← h.2.2 i x, Measure.map_map htest (P.measurable_draw i).of_uncurry_left]
  rw [← h.2.1]
  rfl

private def subwalk {k : ℕ} (σ : Fin k → Fin M.T) (level : ℝ)
    (x : E) (e : Fin k → Point d × ℝ) : E :=
  (List.finRange k).foldl (fun z j => P.step (σ j) level z (e j)) x

private theorem measurable_subwalk {k : ℕ} (σ : Fin k → Fin M.T) (level : ℝ) :
    Measurable (Function.uncurry (P.subwalk σ level)) := by
  suffices h : ∀ (f : E × (Fin k → Point d × ℝ) → E), Measurable f →
      Measurable (fun p => P.subwalk σ level (f p) p.2) from h _ measurable_fst
  unfold subwalk
  induction List.finRange k with
  | nil => exact fun _ hf => hf
  | cons i l ih =>
    intro f hf
    exact ih _ (P.measurable_step (σ i) measurable_const hf measurable_snd.eval)

private theorem subwalk_succ (k : ℕ) (σ : Fin (k+1) → Fin M.T) (level : ℝ)
    (x : E) {A : Set E} (hA : MeasurableSet A) :
    let μ := M.toSamplerData.proposal.prod unitDraw
    let τ := fun j : Fin k => σ j.succ
    ((Measure.pi fun _ : Fin (k+1) => μ).map (P.subwalk σ level x)) A =
      ∫⁻ y, ((Measure.pi fun _ : Fin k => μ).map (P.subwalk τ level y)) A
        ∂μ.map (P.step (σ 0) level x) := by
  intro μ τ
  let ν := Measure.pi fun _ : Fin k => μ
  let F := Function.uncurry (P.subwalk τ level)
  have hF : Measurable F := P.measurable_subwalk _ _
  have hstep : Measurable (P.step (σ 0) level x) :=
    P.measurable_step _ measurable_const measurable_const measurable_id
  have split := (measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => μ) 0)
  have push := (show MeasurePreserving (P.step (σ 0) level x) μ
    (μ.map (P.step (σ 0) level x)) from ⟨hstep, rfl⟩).prod (MeasurePreserving.id ν)
  have he : P.subwalk σ level x = F ∘
      (Prod.map (P.step (σ 0) level x) id ∘ MeasurableEquiv.piFinSuccAbove _ 0) := by
    funext w
    simp only [F, Function.comp_apply, Prod.map_apply, Function.uncurry, id_eq,
      subwalk, List.finRange_succ, List.foldl_cons, List.foldl_map, τ,
      MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv, Equiv.coe_fn_symm_mk,
      Fin.removeNth, Fin.succAbove_zero]
  rw [he, ← Measure.map_map hF (push.comp split).measurable, (push.comp split).map_eq,
    Measure.map_apply hF hA, Measure.prod_apply (hA.preimage hF)]
  exact lintegral_congr fun y => (Measure.map_apply
    (P.measurable_subwalk τ level).of_uncurry_left hA).symm

/-- Equality in law from any fixed seed for two realizations. No smooth
reversibility assumption on the second realization is needed. -/
theorem map_walk_eq (h : P.Realizes π L K) (h' : P'.Realizes π L K)
    (level : ℝ) (x : E) :
    (Measure.pi fun _ : Fin M.T => M.toSamplerData.proposal.prod unitDraw).map (P.walk level x) =
    (Measure.pi fun _ : Fin M.T => M.toSamplerData.proposal.prod unitDraw).map (P'.walk level x) := by
  let μ := M.toSamplerData.proposal.prod unitDraw
  suffices he : ∀ k (σ : Fin k → Fin M.T) (y : E),
      (Measure.pi fun _ : Fin k => μ).map (P.subwalk σ level y) =
      (Measure.pi fun _ : Fin k => μ).map (P'.subwalk σ level y) from he M.T id x
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro σ y
    ext A hA
    rw [P.subwalk_succ k σ level y hA, P'.subwalk_succ k σ level y hA,
      P.map_step_of_realizes h, P'.map_step_of_realizes h']
    exact lintegral_congr fun z => congrArg (fun ρ : Measure E => ρ A) (ih _ z)

end NestedSampling.RankPresentation
