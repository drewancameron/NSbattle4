module

public import RankPresentation
public import RefreshTransport
public import EvidenceCentre
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # Rank presentations for transported priors and target transitions

The model supplies the mass coordinate and independent attempt noise.
A measurable change of coordinates transports the prior and every proposed
destination. The target likelihood only needs to induce the same strict order.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace NestedSampling.RankPresentation

variable {E : Type*} [MeasurableSpace E] {d : ℕ} (M : Model d) (e : Point d ≃ᵐ E)
  (K : Fin M.T → Kernel E E) (hK : ∀ i, IsMarkovKernel (K i))

section
variable (L : E → ℝ) (hL : Measurable L) (hn : ∀ y, 0 ≤ L y)
  (ho : ∀ x y, L (e x) < L (e y) ↔ M.mass y < M.mass x)

/-- G5.2–5 in the target coordinates. Each physical draw is transported
before imposing the strict likelihood cut, including at a tied seed. -/
def transport : RankPresentation (transportSchedule M e K hK) E where
  encode := e
  measurable_encode := e.measurable
  likelihood := L
  measurable_likelihood := hL
  nonneg := hn
  order := ho
  draw i y w := e ((transportSchedule M e K hK).draw i (e.symm y) w)
  measurable_draw i := e.measurable.comp
    (((transportSchedule M e K hK).measurable_draw i).comp
      ((e.symm.measurable.comp measurable_fst).prodMk measurable_snd))
  intertwine i x w := by rw [e.symm_apply_apply]

@[simp] theorem transport_prior :
    (transport M e K hK L hL hn ho).prior = M.prior.map e := rfl

/-- Exact attempted destination law for every target point, without an
almost-everywhere qualification on the starting state. -/
theorem transport_draw_law (i : Fin M.T) (y : E) :
    (M.toSamplerData.proposal.prod unitDraw).map
      ((transport M e K hK L hL hn ho).draw i y) = K i y :=
  transportSchedule_law M e K hK i y

include hK hL hn ho in
/-- A reversible schedule and the target presentation live on the original
primitive probability spaces. The order of the factors is unchanged. -/
theorem exists_reversible_transport (hrev : ∀ i, (K i).IsReversible (M.prior.map e)) :
    ∃ (S : RefreshSchedule M) (P : RankPresentation S E), S.Reversible ∧
      P.encode = e ∧ P.prior = M.prior.map e ∧ P.likelihood = L ∧
      ∀ i y, (M.toSamplerData.proposal.prod unitDraw).map (P.draw i y) = K i y :=
  ⟨transportSchedule M e K hK, transport M e K hK L hL hn ho,
    transportSchedule_reversible M e K hK hrev, rfl, rfl, rfl,
    transport_draw_law M e K hK L hL hn ho⟩

end

section
variable (φ : ℝ → ℝ) (hm : StrictMonoOn φ (Ioc 0 1)) (hn : ∀ u ∈ Ioc 0 1, 0 ≤ φ u)

/-- Only values on the attained likelihood interval matter. Strict increase
there gives Borel measurability even if the transform has jumps. -/
def ofStrictMono : RankPresentation (transportSchedule M e K hK) E := by
  have hI (x : Point d) : M.likelihood x ∈ Ioc (0 : ℝ) 1 :=
    ⟨M.likelihood_pos x, M.likelihood_le_one x⟩
  let L := fun y => φ (M.likelihood (e.symm y))
  have hL : Measurable L := by
    let g : E → Ioc (0 : ℝ) 1 := fun y => ⟨M.likelihood (e.symm y), hI _⟩
    have hg : Measurable g :=
      (M.toSamplerData.likelihood_measurable.comp e.symm.measurable).subtype_mk
    have hφ : Monotone (fun u : Ioc (0 : ℝ) 1 => φ u) :=
      fun u v huv => hm.monotoneOn u.2 v.2 huv
    exact hφ.measurable.comp hg
  apply transport M e K hK L hL (fun y => hn _ (hI _))
  intro x y
  simp only [L,e.symm_apply_apply,hm.lt_iff_lt (hI x) (hI y),M.likelihood_lt_iff_mass_lt]

include hK hm hn in
/-- An arbitrary strictly increasing nonnegative transform of the original
likelihood on (0,1] preserves the same prior and all attempted transitions. -/
theorem exists_reversible_of_strictMono (hrev : ∀ i, (K i).IsReversible (M.prior.map e)) :
    ∃ (S : RefreshSchedule M) (P : RankPresentation S E), S.Reversible ∧
      P.encode = e ∧ P.prior = M.prior.map e ∧
      P.likelihood = (fun y => φ (M.likelihood (e.symm y))) ∧
      ∀ i y, (M.toSamplerData.proposal.prod unitDraw).map (P.draw i y) = K i y :=
  ⟨transportSchedule M e K hK, ofStrictMono M e K hK φ hm hn,
    transportSchedule_reversible M e K hK hrev, rfl, rfl, rfl,
    transportSchedule_law M e K hK⟩

end
end NestedSampling.RankPresentation
