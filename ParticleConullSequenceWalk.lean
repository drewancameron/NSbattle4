module

public import ParticleConullSequenceBase

/-! # Walk law for arbitrary measurable draws

The law at each seed includes the case of a proposal exactly at the
threshold, with the entire old seed retained on rejection. Independence
of the remaining attempts then carries the identity through the walk. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Conull.Presentation
variable {d : ℕ} {M : Model d} {S : RefreshSchedule M} {E : Type*}
  [MeasurableSpace E] (P : Presentation S E)
  {D : Fin M.T → E → Point d × ℝ → E}
  {π : Measure E} {z : E → ℝ} {K : Fin M.T → Kernel E E}

private theorem simStep_law_eq (h : P.Realizes π z K)
    (hD : ∀ i, Measurable (Function.uncurry (D i)))
    (hl : ∀ i y, (M.toSamplerData.proposal.prod unitDraw).map (D i y) = K i y)
    (i : Fin M.T) (level : ℝ) (x : E) :
    (M.toSamplerData.proposal.prod unitDraw).map (P.simStep D i level x) =
      (M.toSamplerData.proposal.prod unitDraw).map (P.simStep P.draw i level x) := by
  let accept (y : E) := if level < P.likelihood y then y else x
  have ha : Measurable accept := Measurable.ite
    (measurableSet_lt measurable_const P.measurable_likelihood) measurable_id measurable_const
  change Measure.map (accept ∘ D i x) _ = Measure.map (accept ∘ P.draw i x) _
  rw [← Measure.map_map ha (hD i).of_uncurry_left,
    ← Measure.map_map ha (P.measurable_draw i).of_uncurry_left, hl, h.2.2]

private def simFold (D : Fin M.T → E → Point d × ℝ → E) {k : ℕ}
    (σ : Fin k → Fin M.T) (level : ℝ) (x : E) (e : Fin k → Point d × ℝ) : E :=
  (List.finRange k).foldl (fun y j => P.simStep D (σ j) level y (e j)) x

private theorem measurable_simFold (hD : ∀ i, Measurable (Function.uncurry (D i)))
    {k : ℕ} (σ : Fin k → Fin M.T) (level : ℝ) :
    Measurable (Function.uncurry (P.simFold D σ level)) := by
  suffices h : ∀ (f : E × (Fin k → Point d × ℝ) → E), Measurable f →
      Measurable (fun p => P.simFold D σ level (f p) p.2) from h _ measurable_fst
  unfold simFold
  induction List.finRange k with
  | nil => exact fun _ hf => hf
  | cons i l ih =>
    intro f hf
    exact ih _ (P.measurable_simStep hD (σ i) measurable_const hf measurable_snd.eval)

private theorem simFold_succ (hD : ∀ i, Measurable (Function.uncurry (D i)))
    (k : ℕ) (σ : Fin (k+1) → Fin M.T) (level : ℝ) (x : E) {A : Set E} (hA : MeasurableSet A) :
    let μ := M.toSamplerData.proposal.prod unitDraw
    let τ := fun j : Fin k => σ j.succ
    ((Measure.pi fun _ : Fin (k+1) => μ).map (P.simFold D σ level x)) A =
      ∫⁻ y, ((Measure.pi fun _ : Fin k => μ).map (P.simFold D τ level y)) A
        ∂μ.map (P.simStep D (σ 0) level x) := by
  intro μ τ
  let ν := Measure.pi fun _ : Fin k => μ
  let F := Function.uncurry (P.simFold D τ level)
  have hF : Measurable F := P.measurable_simFold hD _ _
  have hstep : Measurable (P.simStep D (σ 0) level x) :=
    P.measurable_simStep hD _ measurable_const measurable_const measurable_id
  have split := measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => μ) 0
  have push := (show MeasurePreserving (P.simStep D (σ 0) level x) μ
    (μ.map (P.simStep D (σ 0) level x)) from ⟨hstep, rfl⟩).prod (MeasurePreserving.id ν)
  have he : P.simFold D σ level x = F ∘
      (Prod.map (P.simStep D (σ 0) level x) id ∘ MeasurableEquiv.piFinSuccAbove _ 0) := by
    funext w
    simp only [F, Function.comp_apply, Prod.map_apply, Function.uncurry, id_eq,
      simFold, List.finRange_succ, List.foldl_cons, List.foldl_map, τ,
      MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv, Equiv.coe_fn_symm_mk,
      Fin.removeNth, Fin.succAbove_zero]
  rw [he, ← Measure.map_map hF (push.comp split).measurable, (push.comp split).map_eq,
    Measure.map_apply hF hA, Measure.prod_apply (hA.preimage hF)]
  exact lintegral_congr fun y => (Measure.map_apply
    (P.measurable_simFold hD τ level).of_uncurry_left hA).symm

/-- Walk laws agree for every seed when the attempted kernels agree everywhere. -/
theorem simWalk_law_eq (h : P.Realizes π z K)
    (hD : ∀ i, Measurable (Function.uncurry (D i)))
    (hl : ∀ i y, (M.toSamplerData.proposal.prod unitDraw).map (D i y) = K i y)
    (level : ℝ) (x : E) :
    (Measure.pi fun _ : Fin M.T => M.toSamplerData.proposal.prod unitDraw).map
        (P.simWalk D level x) =
      (Measure.pi fun _ : Fin M.T => M.toSamplerData.proposal.prod unitDraw).map
        (P.simWalk P.draw level x) := by
  let μ := M.toSamplerData.proposal.prod unitDraw
  suffices he : ∀ k (σ : Fin k → Fin M.T) (y : E),
      (Measure.pi fun _ : Fin k => μ).map (P.simFold D σ level y) =
      (Measure.pi fun _ : Fin k => μ).map (P.simFold P.draw σ level y) from he M.T id x
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro σ y
    ext A hA
    rw [P.simFold_succ hD k σ level y hA, P.simFold_succ P.measurable_draw k σ level y hA,
      P.simStep_law_eq h hD hl]
    exact lintegral_congr fun w => congrArg (fun ρ : Measure E => ρ A) (ih _ w)

end ParticleReview.Conull.Presentation
