module

public import ParticleConullBase

/-! # A common set of full measure for the attempted transitions

Start from a measurable set of good states. At depth n + 1 keep the states
from which every proposal reaches the depth n set almost surely. Invariance
makes each depth conull. Their intersection works for every finite number
of attempts, even when the kernels charge the diagonal. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
namespace ParticleReview.Conull

section Kernels
variable {E ι : Type*} [MeasurableSpace E] {π : Measure E} (K : ι → Kernel E E)

/-- Stability concerns each starting state in the set, with an exceptional
set of destinations that can depend on both the state and the kernel. -/
def Stable (A : Set E) : Prop := ∀ x ∈ A, ∀ i, ∀ᵐ y ∂K i x, y ∈ A

private def goodAt (B : Set E) : ℕ → Set E
  | 0 => B
  | n + 1 => {x | ∀ i, ∀ᵐ y ∂K i x, y ∈ goodAt B n}

variable [Countable ι]

private theorem measurableSet_goodAt {B : Set E} (hB : MeasurableSet B) (n : ℕ) :
    MeasurableSet (goodAt K B n) := by
  induction n with
  | zero => exact hB
  | succ n ih =>
    rw [goodAt, ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    exact measurableSet_eq_fun ((K i).measurable_coe ih.compl) measurable_const

private theorem ae_goodAt (hinv : ∀ i, (K i).Invariant π)
    {B : Set E} (hB : ∀ᵐ x ∂π, x ∈ B) (n : ℕ) : ∀ᵐ x ∂π, x ∈ goodAt K B n := by
  induction n with
  | zero => exact hB
  | succ n ih =>
    apply ae_all_iff.mpr
    intro i
    apply Measure.ae_ae_of_ae_comp
    rwa [(hinv i).def]

/-- The original predicate need only hold almost surely. In particular no
measurability assumption on equality in an encoded target is needed. -/
theorem exists_stable (hinv : ∀ i, (K i).Invariant π)
    {p : E → Prop} (hp : ∀ᵐ x ∂π, p x) :
    ∃ A : Set E, MeasurableSet A ∧ (∀ᵐ x ∂π, x ∈ A) ∧ (∀ x ∈ A, p x) ∧ Stable K A := by
  obtain ⟨B, hB, hmB, hBp⟩ := hp.exists_measurable_mem
  refine ⟨⋂ n, goodAt K B n, MeasurableSet.iInter (measurableSet_goodAt K hmB), ?_, ?_, ?_⟩
  · simp only [mem_iInter, ae_all_iff]
    exact ae_goodAt K hinv hB
  · exact fun x hx => hBp x (mem_iInter.mp hx 0)
  · intro x hx i
    simp only [mem_iInter, ae_all_iff]
    exact fun n => (mem_iInter.mp hx (n + 1)) i

theorem exists_stable_of_reversible (hm : ∀ i, IsMarkovKernel (K i))
    (hrev : ∀ i, (K i).IsReversible π) {p : E → Prop} (hp : ∀ᵐ x ∂π, p x) :
    ∃ A : Set E, MeasurableSet A ∧ (∀ᵐ x ∂π, x ∈ A) ∧ (∀ x ∈ A, p x) ∧ Stable K A :=
  exists_stable K (fun i => by
    let := hm i
    exact (hrev i).invariant) hp

end Kernels

namespace Presentation
variable {d : ℕ} {M : Model d} {S : RefreshSchedule M} {E : Type*}
  [MeasurableSpace E] (P : Presentation S E)

/-- The rank is correct pointwise on one conull set, and the coupling
and return to that set hold jointly for almost every fresh attempt. -/
theorem exists_stable (hrev : S.Reversible) :
    ∃ A : Set (Point d), MeasurableSet A ∧ (∀ᵐ x ∂M.prior, x ∈ A) ∧
      ∀ x ∈ A, P.rank (P.encode x) = M.mass x ∧
        ∀ i, ∀ᵐ w ∂(M.toSamplerData.proposal.prod unitDraw),
          S.draw i x w ∈ A ∧ P.draw i (P.encode x) w = P.encode (S.draw i x w) := by
  obtain ⟨A, hm, ha, hg, hs⟩ := exists_stable_of_reversible S.kernel S.markov hrev
    (P.rank_encode.and (ae_all_iff.mpr P.intertwine))
  refine ⟨A, hm, ha, fun x hx => ⟨(hg x hx).1, fun i => ?_⟩⟩
  have hdraw : Measurable (S.draw i x) :=
    (S.measurable_draw i).comp (measurable_const.prodMk measurable_id)
  have h := hs x hx i
  rw [← S.law i x] at h
  exact (ae_of_ae_map hdraw.aemeasurable h).and ((hg x hx).2 i)

end Presentation
end ParticleReview.Conull
