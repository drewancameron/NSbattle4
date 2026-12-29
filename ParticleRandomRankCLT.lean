module

public import ParticleConullNative
public import ParticleConullPlane
public import ParticleConullLift
public import ParticleRandomRankKernel
public import ParticleRandomRankAtomless

/-! # Standard Borel priors with arbitrary score atoms

One construction supplies every horizon and every finite family of reports.
The score orders the prior. Its value can be used separately as a bounded
evidence payoff. The state with lower randomized rank wins a strict comparison. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview
namespace Conull
variable {d t : ℕ} {M : Model d} {S : RefreshSchedule M} {E : Type*}
  [MeasurableSpace E]

theorem plane_uniform (ht : 0 < t) : HasUniform (Plateau.witness t ht) :=
  ⟨angle,measurable_angle,map_mass_angle t ht⟩

/-- All ordinary records are allowed with the lifted covariance. For the
native formula only the ordinary records need strict support. -/
def Presentation.Laws (P : Presentation S E) (K : Fin M.T → Kernel E E) : Prop :=
  ∀ {H : ℝ}, 0 ≤ H → ∀ {a : ℕ} (Q : Fin a → TargetReport E H),
    JointLimit P.targetLaw (fun i => P.targetStatistic (Q i)) (fun i => P.targetCentre (Q i))
      (reportCov S (fun i => P.lift (Q i))) ∧
    ((∀ i, P.Supported (Q i)) →
      JointLimit P.targetLaw (fun i => P.targetStatistic (Q i)) (fun i => P.targetCentre (Q i))
        (P.targetReportCov K Q))

variable [StandardBorelSpace E] (μ : Measure E) [IsProbabilityMeasure μ]

/-- A uniform measurable rank suffices, including when the best rank is
unattained. The auxiliary smooth model is supplied by the theorem. -/
theorem rankedCLT (z : E → ℝ) (hz : Measurable z) (hu : μ.map z = unitDraw)
    (ht : 0 < t) (K : Fin t → Kernel E E) (hK : ∀ i, IsMarkovKernel (K i))
    (hrev : ∀ i, (K i).IsReversible μ) :
    ∃ (S : RefreshSchedule (Plateau.witness t ht)) (P : Presentation S E),
      P.Realizes μ z K ∧ S.Reversible ∧ P.Laws K := by
  obtain ⟨S,P,h,hS⟩ := exists_presentation _ (plane_uniform ht) μ z hz hu K hK hrev
  refine ⟨S,P,h,hS,?_⟩
  intro H hH a Q
  exact ⟨P.targetJointCLT hS hH Q,P.supportedJointCLT hS h hH Q⟩

end Conull
namespace RandomRank
open Conull
variable {t : ℕ} {E : Type*} [MeasurableSpace E] [StandardBorelSpace E]
  (μ : Measure E) [IsProbabilityMeasure μ] {L : E → ℝ}

/-- P2 with a fresh independent uniform at each attempt, including diagonal
moves. The actual pair is retained on rejection. No atom hypothesis or
irreducibility assumption is imposed on the score or the moves. -/
theorem scoreCLT (hL : Measurable L) (ht : 0 < t) (K : Fin t → Kernel E E)
    (hK : ∀ i, IsMarkovKernel (K i)) (hrev : ∀ i, (K i).IsReversible μ) :
    ∃ (S : RefreshSchedule (Plateau.witness t ht)) (P : Presentation S (E × ℝ)),
      P.Realizes (μ.prod unitDraw) (rank μ L) (fun i => augment (K i)) ∧
      S.Reversible ∧ P.Laws (fun i => augment (K i)) := by
  apply rankedCLT _ _ (measurable_rank μ hL) (map_rank μ hL) ht
  · intro i
    let := hK i
    infer_instance
  · intro i
    let := hK i
    exact augment_reversible (K i) (hrev i)

/-- If the score law is atomless the original space already has a uniform
rank and needs no extra coordinate. -/
theorem atomlessCLT (hL : Measurable L) [NullSingletonClass (μ.map L)]
    (ht : 0 < t) (K : Fin t → Kernel E E)
    (hK : ∀ i, IsMarkovKernel (K i)) (hrev : ∀ i, (K i).IsReversible μ) :
    ∃ (S : RefreshSchedule (Plateau.witness t ht)) (P : Presentation S E),
      P.Realizes μ (scoreRank μ L) K ∧ S.Reversible ∧ P.Laws K :=
  rankedCLT μ _ (measurable_scoreRank μ hL) (scoreRank_preserving μ hL).map_eq ht K hK hrev

end RandomRank
end ParticleReview
