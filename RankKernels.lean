module

public import RankBalance
public import RankSection
public import RankNativeCLT
public import RankTransport

/-! # Target priors and likelihoods with arbitrary reversible proposals

The finite list of kernels is specified directly on the target space. Each
factor is reversible with respect to the target prior. The unconstrained
proposal law holds at every seed and the record CLT uses the target sampler. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace NestedSampling.RankPresentation
variable {d : ℕ} (M : Model d) {E : Type*} [MeasurableSpace E]

/-- Strictly increasing transformations on the attained likelihood range can
have jumps. The measurable equivalence need not be continuous. -/
theorem strictMono_record_clt (e : Point d ≃ᵐ E) (K : Fin M.T → Kernel E E)
    (hK : ∀ i, IsMarkovKernel (K i)) (hrev : ∀ i, (K i).IsReversible (M.prior.map e))
    (φ : ℝ → ℝ) (hm : StrictMonoOn φ (Ioc 0 1)) (hn : ∀ u ∈ Ioc 0 1, 0 ≤ φ u)
    {H : ℝ} (hH : 0 ≤ H) :
    (ofStrictMono M e K hK φ hm hn).TargetRecordCLT hH :=
  (ofStrictMono M e K hK φ hm hn).targetRecord_clt
    (transportSchedule_reversible M e K hK hrev) hH

variable [StandardBorelSpace E]

/-- A projection with a measurable section may collapse whole likelihood
shells. Only the likelihood order has to agree, including ties. -/
theorem projected_record_clt (f : Point d → E) (hf : Measurable f) (g : E → Point d)
    (hg : Measurable g) (hfg : Function.RightInverse g f)
    (L : E → ℝ) (hL : Measurable L) (hn : ∀ y, 0 ≤ L y)
    (ho : ∀ x y, L (f x) < L (f y) ↔ M.mass y < M.mass x)
    (K : Fin M.T → Kernel E E) (hK : ∀ i, IsMarkovKernel (K i))
    (hrev : ∀ i, (K i).IsReversible (M.prior.map f)) :
    ∃ (S : RefreshSchedule M) (P : RankPresentation S E),
      P.encode = f ∧ P.Realizes (M.prior.map f) L K ∧ S.Reversible ∧
      ∀ {H : ℝ} (hH : 0 ≤ H), P.TargetRecordCLT hH := by
  obtain ⟨S,P,he,hr,hs,_⟩ := exists_rankLift M f hf g hg hfg L hL hn ho K hK hrev
  exact ⟨S,P,he,hr,hs,fun hH => P.targetRecord_clt hs hH⟩

/-- A measurable parametrization of the target by decreasing likelihood
rank. Its image of open-unit-interval volume is the prior. Surjectivity on
[0,1) includes the maximizing point and gives an exact lift for every seed. -/
theorem quantile_record_clt (Q : ℝ → E) (hQ : Measurable Q)
    (hsurj : SurjOn Q (Ico (0:ℝ) 1) univ)
    (L : E → ℝ) (hL : Measurable L) (hn : ∀ y, 0 ≤ L y)
    (ho : StrictAntiOn (L ∘ Q) (Ico (0:ℝ) 1))
    (K : Fin M.T → Kernel E E) (hK : ∀ i, IsMarkovKernel (K i))
    (hrev : ∀ i, (K i).IsReversible ((volume.restrict (Ioo (0:ℝ) 1)).map Q)) :
    ∃ (S : RefreshSchedule M) (P : RankPresentation S E),
      P.encode = Q ∘ M.mass ∧ P.Realizes ((volume.restrict (Ioo (0:ℝ) 1)).map Q) L K ∧
      S.Reversible ∧ ∀ {H : ℝ} (hH : 0 ≤ H), P.TargetRecordCLT hH := by
  have hbij : BijOn Q (Ico (0:ℝ) 1) univ :=
    ⟨fun _ _ => mem_univ _, fun _ ha _ hb he => ho.injOn ha hb (congrArg L he), hsurj⟩
  obtain ⟨g,hg,hfg⟩ := exists_quantileSection M Q hQ hbij
  have he : M.prior.map (Q ∘ M.mass) = (volume.restrict (Ioo (0:ℝ) 1)).map Q := by
    rw [← Measure.map_map hQ M.measurable_mass, M.map_mass]
  rw [← he] at hrev ⊢
  exact projected_record_clt M (Q ∘ M.mass) (hQ.comp M.measurable_mass) g hg hfg L hL hn
    (fun x y => ho.lt_iff_gt ⟨ENNReal.toReal_nonneg, M.mass_lt_one x⟩
      ⟨ENNReal.toReal_nonneg, M.mass_lt_one y⟩) K hK hrev

end NestedSampling.RankPresentation
