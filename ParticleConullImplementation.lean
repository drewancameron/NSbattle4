module

public import ParticleConullTraceLaw
public import ParticleRandomRankRunScore

/-! # Joint reports for independently implemented comparisons and proposals

The supplied draws can be correct only at almost every seed. A comparator
may be specified only on the full set actually used by the simulation.
The resulting vector is measurable for the completed row law. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
open NestedSampling.RankPresentation (Sequence)
namespace ParticleReview.Conull.Presentation
variable {d a : ℕ} {M : Model d} {S : RefreshSchedule M} {E : Type*}
    [MeasurableSpace E] [MeasurableEq E] (P : Presentation S E) {π : Measure E} {z : E → ℝ}
    {K : Fin M.T → Kernel E E} {H : ℝ} {D : Fin M.T → E → Point d × ℝ → E}
    (hrev : S.Reversible) (h : P.Realizes π z K) (hinv : ∀ i, (K i).Invariant π)
    (hD : ∀ i, Measurable (Function.uncurry (D i)))
    (hl : ∀ i, ∀ᵐ y ∂π, (M.toSamplerData.proposal.prod unitDraw).map (D i y) = K i y)

include hrev h hinv hD hl

theorem simJointCLT_ae (hH : 0 ≤ H) (Q : Fin a → TargetReport E H)
    (hQ : ∀ i, P.Supported (Q i)) :
    JointLimit P.targetLaw (fun i n ζ => P.traceStatistic (Q i) n (P.simSequence D n ζ))
      (fun i => P.targetCentre (Q i)) (P.targetReportCov K Q) :=
  P.traceJointCLT hrev h hH Q hQ (P.measurable_simSequence hD)
    (P.simSequence_law_eq_ae h hinv hD hl)

theorem simJointCLT_congr {X : ∀ n, TargetNoise M E n → Sequence E n}
    (he : ∀ n, P.simSequence D n =ᵐ[P.targetLaw n] X n)
    (hH : 0 ≤ H) (Q : Fin a → TargetReport E H) (hQ : ∀ i, P.Supported (Q i)) :
    JointLimit P.targetLaw (fun i n ζ => P.traceStatistic (Q i) n (X n ζ))
      (fun i => P.targetCentre (Q i)) (P.targetReportCov K Q) := by
  refine (P.simJointCLT_ae hrev h hinv hD hl hH Q hQ).transfer fun n => ?_
  refine IdentDistrib.of_ae_eq (Measurable.of_eval fun i =>
    (P.measurable_traceStatistic (Q i) n).comp (P.measurable_simSequence hD n)).aemeasurable ?_
  filter_upwards [he n] with ζ hζ
  rw [hζ]

theorem orderedJointCLT {B : Set E} (hB : ∀ᵐ x ∂π, x ∈ B) (R : E → E → Prop)
    (hR : ∀ x ∈ B, ∀ y ∈ B, R x y ↔ z y < z x)
    (hH : 0 ≤ H) (Q : Fin a → TargetReport E H) (hQ : ∀ i, P.Supported (Q i)) :
    JointLimit P.targetLaw
      (fun i n ζ => P.traceStatistic (Q i) n (RandomRank.orderedSequence M D R n ζ))
      (fun i => P.targetCentre (Q i)) (P.targetReportCov K Q) :=
  P.simJointCLT_congr hrev h hinv hD hl (P.simSequence_ordered h hinv hD hl hB R hR) hH Q hQ

end ParticleReview.Conull.Presentation
