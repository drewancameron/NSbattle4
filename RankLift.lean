module

public import RankRecordCLT
public import RankDisintegration
public import RankLiftBalance
public import RefreshDraw
import Mathlib.Probability.Kernel.Composition.CompMap

/-! # Lifting every reversible target move through a measurable rank map

A conditional draw restores the coordinates discarded by the rank map.
The measurable section lets us realize the lifted kernel with a draw that
only sees the projected seed. Thus the target algorithm works pathwise
and the attempted destination law holds even at exceptional seeds. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace NestedSampling.RankPresentation
variable {d : ℕ} {M : Model d} {E : Type*} [MeasurableSpace E]

/-- The target model and the unconstrained proposal law at every attempt and seed. -/
def Realizes {S : RefreshSchedule M} (P : RankPresentation S E)
    (π : Measure E) (L : E → ℝ) (K : Fin M.T → Kernel E E) : Prop :=
  P.prior = π ∧ P.likelihood = L ∧ ∀ i y,
    (M.toSamplerData.proposal.prod unitDraw).map (P.draw i y) = K i y

variable [StandardBorelSpace E] (M : Model d)

/-- A measurable rank-preserving map with a measurable right inverse suffices.
There is no injectivity condition on the projection or commutation condition
on the target kernels. One construction works for all finite horizons. -/
theorem exists_rankLift (f : Point d → E) (hf : Measurable f) (g : E → Point d)
    (hg : Measurable g) (hfg : Function.RightInverse g f)
    (L : E → ℝ) (hL : Measurable L) (hn : ∀ y, 0 ≤ L y)
    (ho : ∀ x y, L (f x) < L (f y) ↔ M.mass y < M.mass x)
    (K : Fin M.T → Kernel E E) (hK : ∀ i, IsMarkovKernel (K i))
    (hrev : ∀ i, (K i).IsReversible (M.prior.map f)) :
    ∃ (S : RefreshSchedule M) (P : RankPresentation S E),
      P.encode = f ∧ P.Realizes (M.prior.map f) L K ∧ S.Reversible ∧
      ∀ {H : ℝ} (hH : 0 ≤ H), P.RecordPathCLT hH := by
  obtain ⟨D,hD,hjoint,hproj⟩ := exists_rankDisintegration M f hf g hg hfg
  have hmap : D.map f = Kernel.id := by
    ext y A hA
    rw [Kernel.map_apply _ hf, hproj, Kernel.id_apply]
  let R := fun i => (D ∘ₖ K i).comap f hf
  have hm (i) : IsMarkovKernel (R i) := by
    have := hK i
    unfold R
    infer_instance
  let A := RefreshSchedule.ofKernels M R hm
  let draw := fun i y => A.draw i (g y)
  have hd (i) : Measurable (Function.uncurry (draw i)) :=
    (A.measurable_draw i).comp ((hg.comp measurable_fst).prodMk measurable_snd)
  have law (i y) : (M.toSamplerData.proposal.prod unitDraw).map (draw i y) = (D ∘ₖ K i) y := by
    rw [show draw i y = A.draw i (g y) from rfl, A.law]
    change ((D ∘ₖ K i).comap f hf) (g y) = _
    rw [Kernel.comap_apply, hfg y]
  let S : RefreshSchedule M := {
    kernel := R
    markov := hm
    draw := fun i x => draw i (f x)
    measurable_draw := fun i => (hd i).comp ((hf.comp measurable_fst).prodMk measurable_snd)
    law := fun i x => law i (f x) }
  let P : RankPresentation S E := {
    encode := f
    measurable_encode := hf
    likelihood := L
    measurable_likelihood := hL
    nonneg := hn
    order := ho
    draw := fun i y => f ∘ draw i y
    measurable_draw := fun i => hf.comp (hd i)
    intertwine := fun _ _ _ => rfl }
  have hr : S.Reversible := by
    intro i
    have := hK i
    exact rankLift_reversible M f hf (K i) D (hrev i) hjoint
  refine ⟨S, P, rfl, ⟨rfl, rfl, ?_⟩, hr, fun hH => P.recordPath_clt hr hH⟩
  intro i y
  change (M.toSamplerData.proposal.prod unitDraw).map (f ∘ draw i y) = K i y
  rw [← Measure.map_map hf (hd i).of_uncurry_left, law, ← Kernel.map_apply _ hf,
    Kernel.map_comp, hmap, Kernel.id_comp]

end NestedSampling.RankPresentation
