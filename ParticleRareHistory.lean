module

public import BirthMartingale
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Integral.Prod

/-! # M2. Integrating the fresh event after a completed history

The event law averages the permutation, survivor index and all attempt
draws. The conditioning history includes the initial sample and exactly
the first k replacements. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Rare
variable {d : ℕ}

theorem live_completed (D : SamplerData d) (n k : ℕ) :
    Measurable[completedFiltration D n k] (fun ω => live D n ω k) := by
  cases k with
  | zero => exact (comap_measurable (completedHistory D n 0)).fst
  | succ k =>
    have hX := (measurable_live_deletionHistory D n k).mono
      (deletionSigma_le_completed_succ D n k) le_rfl
    have he : Measurable[completedFiltration D n (k+1)] (fun ω : Noise D n => ω.2 k) :=
      ((measurable_pi_apply (Fin.last k)).comp measurable_snd).comp
        (comap_measurable (completedHistory D n (k+1)))
    have hi := (measurable_victim D n).comp (hX.prodMk he.fst)
    let : MeasurableSpace (Noise D n) := completedFiltration D n (k+1)
    refine Measurable.of_eval ?_
    intro i
    simp only [live, Function.update_apply]
    exact Measurable.ite (measurableSet_eq_fun measurable_const hi)
      (@measurable_eventBirth d n _ (completedFiltration D n (k+1)) D _ _ _ hX he hi) hX.eval

private theorem event_split (D : SamplerData d) (n k : ℕ) :
    MeasurePreserving (fun ω : Noise D n => (completedHistory D n k ω, ω.2 k))
      (runLaw D n) (((Measure.pi fun _ : Label n => D.prior).prod
        (Measure.pi fun _ : Fin k => eventLaw D n)).prod (eventLaw D n)) := by
  let μ := eventLaw D n
  let I := Measure.pi fun _ : Label n => D.prior
  let P := Measure.pi fun _ : Fin k => μ
  have hsplit : MeasurePreserving (fun w : ℕ → EventNoise D n =>
      ((fun j : Fin k => w j.val), w k)) (Measure.infinitePi fun _ : ℕ => μ) (P.prod μ) := by
    have h := Measure.measurePreserving_swap.comp ((measurePreserving_piFinSuccAbove
      (fun _ : Fin (k+1) => μ) (Fin.last k)).comp (prefix_preserving μ (k+1)))
    convert h using 1
    funext w
    change ((fun j : Fin k => w j.val), w k) =
      ((fun j : Fin k => w ((Fin.last k).succAbove j).val), w k)
    simp
  exact (measurePreserving_prodAssoc I P μ).symm.comp ((MeasurePreserving.id I).prod hsplit)

/-- On any completed-history event, average the next block independently
while keeping the present cloud fixed. -/
theorem setIntegral_event (M : Model d) (n k : ℕ)
    (f : (Label n → Point d) → EventNoise M.toSamplerData n → ℝ)
    (hf : Measurable (Function.uncurry f)) {B : ℝ} (hb : ∀ X e, |f X e| ≤ B)
    {A : Set (Noise M.toSamplerData n)}
    (hA : MeasurableSet[completedFiltration M.toSamplerData n k] A) :
    (∫ ω in A, f (live M.toSamplerData n ω k) (ω.2 k) ∂runLaw M.toSamplerData n) =
      ∫ ω in A, (∫ e, f (live M.toSamplerData n ω k) e ∂eventLaw M.toSamplerData n)
        ∂runLaw M.toSamplerData n := by
  let D := M.toSamplerData
  let H := completedHistory D n k
  let Z := fun ω : Noise D n => (H ω, ω.2 k)
  let P := (Measure.pi fun _ : Label n => D.prior).prod (Measure.pi fun _ : Fin k => eventLaw D n)
  let Q := eventLaw D n
  have hp : MeasurePreserving Z (runLaw D n) (P.prod Q) := event_split D n k
  have hh : MeasurePreserving H (runLaw D n) P := measurePreserving_fst.comp hp
  have hX : Measurable[MeasurableSpace.comap H inferInstance] (fun ω => live D n ω k) :=
    live_completed D n k
  obtain ⟨X,hm,he⟩ := hX.exists_eq_measurable_comp
  obtain ⟨C,hC,rfl⟩ := hA
  let F := fun z : ((Label n → Point d) × (Fin k → EventNoise D n)) × EventNoise D n =>
    f (X z.1) z.2
  have hF : Measurable F := hf.comp ((hm.comp measurable_fst).prodMk measurable_snd)
  have hi : Integrable F (P.prod Q) :=
    .of_bound hF.aestronglyMeasurable B (ae_of_all _ fun _ => hb _ _)
  have hpre : H ⁻¹' C = Z ⁻¹' (C ×ˢ univ) := by ext ω; simp [Z]
  change (∫ ω in H ⁻¹' C, f (live D n ω k) (ω.2 k) ∂runLaw D n) =
    ∫ ω in H ⁻¹' C, (∫ e, f (live D n ω k) e ∂Q) ∂runLaw D n
  simp only [fun ω => congrFun he ω, Function.comp_apply]
  calc
    _ = ∫ z in C ×ˢ univ, F z ∂P.prod Q := by
      rw [hpre, ← hp.map_eq, setIntegral_map (hC.prod MeasurableSet.univ)
        hF.aestronglyMeasurable hp.measurable.aemeasurable]
    _ = ∫ h in C, (∫ e, F (h,e) ∂Q) ∂P := by
      rw [setIntegral_prod F hi.integrableOn]
      simp only [setIntegral_univ]
    _ = _ := by
      rw [← hh.map_eq, setIntegral_map hC
        hF.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable hh.measurable.aemeasurable]

end ParticleReview.Rare
