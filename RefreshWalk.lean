module

public import RefreshSchedule

/-! # The physical walk and its operator for a fixed refreshment schedule -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace NestedSampling.RefreshSchedule
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

def step (i : Fin M.T) (a : ℝ) (x : Point d) (e : Point d × ℝ) : Point d :=
  let y := S.draw i x e
  if M.mass y < a then y else x

/-- Each factor consumes its own independent draw, even on rejection. -/
def walk (a : ℝ) (x : Point d) (steps : Fin M.T → Point d × ℝ) : Point d :=
  (List.finRange M.T).foldl (fun z i => S.step i a z (steps i)) x

theorem measurable_step {A : Type*} [MeasurableSpace A] (i : Fin M.T)
    {a : A → ℝ} {x : A → Point d} {e : A → Point d × ℝ}
    (ha : Measurable a) (hx : Measurable x) (he : Measurable e) :
    Measurable fun u => S.step i (a u) (x u) (e u) := by
  have hy : Measurable (fun u => S.draw i (x u) (e u)) :=
    (S.measurable_draw i).comp (hx.prodMk he)
  exact Measurable.ite (measurableSet_lt (M.measurable_mass.comp hy) ha) hy hx

private theorem measurable_fold {A ι : Type*} [MeasurableSpace A] (σ : ι → Fin M.T)
    {a : A → ℝ} {x : A → Point d} {e : A → ι → Point d × ℝ}
    (ha : Measurable a) (hx : Measurable x) (he : Measurable e) (js : List ι) :
    Measurable fun u => js.foldl (fun z j => S.step (σ j) (a u) z (e u j)) (x u) := by
  induction js generalizing x with
  | nil => exact hx
  | cons j js ih => exact ih (S.measurable_step _ ha hx he.eval)

theorem measurable_walk {A : Type*} [MeasurableSpace A]
    {a : A → ℝ} {x : A → Point d} {e : A → Fin M.T → Point d × ℝ}
    (ha : Measurable a) (hx : Measurable x) (he : Measurable e) :
    Measurable fun u => S.walk (a u) (x u) (e u) :=
  S.measurable_fold id ha hx he _

/-- Strict destination rejection implements the censored transition from
every fixed seed, without discarding boundary seeds. -/
theorem integral_step (i : Fin M.T) (a : ℝ) (x : Point d) (f : Point d → ℝ)
    (hf : Measurable f) :
    (∫ e, f (S.step i a x e) ∂M.toSamplerData.proposal.prod unitDraw) =
      refreshStep M (S.kernel i) a f x := by
  have h : Measurable (S.draw i x) :=
    (S.measurable_draw i).comp (measurable_const.prodMk measurable_id)
  have hg : Measurable (fun y => if M.mass y < a then f y else f x) :=
    Measurable.ite (measurableSet_lt M.measurable_mass measurable_const) hf measurable_const
  rw [refreshStep, ← S.law i x, integral_map h.aemeasurable hg.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ fun e => by simp [step,apply_ite f])

private theorem integral_fold (a : ℝ) (m : ℕ) (σ : Fin m → Fin M.T) (x : Point d)
    (f : Point d → ℝ) (hf : Measurable f) {B : ℝ} (hb : ∀ y, |f y| ≤ B) :
    (∫ w : Fin m → Point d × ℝ, f ((List.finRange m).foldl
      (fun z j => S.step (σ j) a z (w j)) x)
      ∂(Measure.pi fun _ : Fin m => M.toSamplerData.proposal.prod unitDraw)) =
      refreshProduct M (List.ofFn fun j => S.kernel (σ j)) a f x := by
  let Q := M.toSamplerData.proposal.prod unitDraw
  induction m generalizing x with
  | zero => simp [refreshProduct]
  | succ m ih =>
    let σ' := fun j : Fin m => σ j.succ
    let u := fun p : (Point d × ℝ) × (Fin m → Point d × ℝ) =>
      f ((List.finRange m).foldl (fun z j => S.step (σ' j) a z (p.2 j)) (S.step (σ 0) a x p.1))
    have hu : Measurable u := hf.comp (S.measurable_fold σ' measurable_const
      (S.measurable_step _ measurable_const measurable_const measurable_fst) measurable_snd _)
    have huInt : Integrable u (Q.prod (Measure.pi fun _ : Fin m => Q)) :=
      .of_bound hu.aestronglyMeasurable B (ae_of_all _ fun z => hb _)
    have hsplit := (measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => Q) 0).integral_comp' u
    have hfirst : (∫ w : Fin (m+1) → Point d × ℝ, f ((List.finRange (m+1)).foldl
        (fun z j => S.step (σ j) a z (w j)) x) ∂Measure.pi (fun _ => Q)) =
        ∫ p, u p ∂Q.prod (Measure.pi fun _ : Fin m => Q) := by
      simpa only [List.finRange_succ, List.foldl_cons, List.foldl_map, u, σ',
        MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv, Equiv.coe_fn_symm_mk,
        Fin.removeNth, Fin.succAbove_zero] using hsplit
    let Rs := List.ofFn fun j => S.kernel (σ' j)
    have hRs : ∀ R ∈ Rs, IsMarkovKernel R := by
      intro R hR
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hR
      exact S.markov _
    rw [hfirst, integral_prod _ huInt, List.ofFn_succ]
    refine Eq.trans (b := ∫ e, refreshProduct M Rs a f (S.step (σ 0) a x e) ∂Q)
      (integral_congr_ae (ae_of_all _ fun e => ih σ' (S.step (σ 0) a x e))) ?_
    exact S.integral_step (σ 0) a x _ (measurable_refreshProduct M Rs hRs a hf)

theorem integral_walk (a : ℝ) (x : Point d) (f : Point d → ℝ)
    (hf : Measurable f) {B : ℝ} (hb : ∀ y, |f y| ≤ B) :
    (∫ w, f (S.walk a x w) ∂Measure.pi (fun _ : Fin M.T => M.toSamplerData.proposal.prod unitDraw)) =
      refreshProduct M S.moves a f x :=
  S.integral_fold a M.T id x f hf hb

end NestedSampling.RefreshSchedule
