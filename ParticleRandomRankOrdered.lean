module

public import ParticleConullImplementation
public import ParticleConullStopTraceLaw
public import ParticleRandomRankCLT

/-! # Uncapped stops read from a simulation comparing scores directly

The simulator can use its own measurable implementation of the prescribed
kernels. On an atomless score law it runs on the original state space.
Otherwise the auxiliary coordinate resolves ties on score atoms only. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
open NestedSampling.RankPresentation (Sequence)
namespace ParticleReview
namespace Conull
variable {d a : ℕ} {M : Model d} {S : RefreshSchedule M} {E : Type*}
    [MeasurableSpace E] [MeasurableEq E] {π : Measure E} {z : E → ℝ} {H : ℝ}
    {K : Fin M.T → Kernel E E} {D : Fin M.T → E → Point d × ℝ → E}

theorem orderedJointStopped (P : Presentation S E)
    (hrev : S.Reversible) (h : P.Realizes π z K) (hinv : ∀ i, (K i).Invariant π)
    (hD : ∀ i, Measurable (Function.uncurry (D i)))
    (hl : ∀ i, ∀ᵐ y ∂π, (M.toSamplerData.proposal.prod unitDraw).map (D i y) = K i y)
    {X : ∀ n, Presentation.TargetNoise M E n → Sequence E n}
    (he : ∀ n, P.simSequence D n =ᵐ[P.targetLaw n] X n)
    (hH : 0 ≤ H) (Q : Fin a → Stopped P H) :
    JointLimit P.targetLaw (fun i n ζ => (Q i).traceObserved n (X n ζ))
      (fun i => P.targetCentre (Q i).comparison)
      (P.targetReportCov K (fun i => (Q i).comparison)) := by
  refine (simJointStopped P hrev h hinv hD hl hH Q).transfer fun n => ?_
  refine IdentDistrib.of_ae_eq (Measurable.of_eval fun i =>
    ((Q i).measurable_traceObserved n).comp (P.measurable_simSequence hD n)).aemeasurable ?_
  filter_upwards [he n] with ζ hζ
  rw [hζ]

end Conull
namespace RandomRank
open Conull
variable {d a : ℕ} {M : Model d} {S : RefreshSchedule M} {E : Type*}
  [MeasurableSpace E] [StandardBorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
  {L : E → ℝ} {H : ℝ} {K : Fin M.T → Kernel E E}

theorem scoreOrderStopped (P : Presentation S (E × ℝ)) (hL : Measurable L)
    (hrev : S.Reversible)
    (h : P.Realizes (μ.prod unitDraw) (rank μ L) (fun i => augment (K i)))
    (hK : ∀ i, IsMarkovKernel (K i)) (hr : ∀ i, (K i).IsReversible μ)
    {D : Fin M.T → E × ℝ → Point d × ℝ → E × ℝ}
    (hD : ∀ i, Measurable (Function.uncurry (D i)))
    (hl : ∀ i, ∀ᵐ y ∂μ.prod unitDraw,
      (M.toSamplerData.proposal.prod unitDraw).map (D i y) = augment (K i) y)
    (hH : 0 ≤ H) (Q : Fin a → Stopped P H) :
    JointLimit P.targetLaw
      (fun i n ζ => (Q i).traceObserved n (orderedSequence M D (scoreOrder μ L) n ζ))
      (fun i => P.targetCentre (Q i).comparison)
      (P.targetReportCov (fun i => augment (K i)) (fun i => (Q i).comparison)) := by
  have hi : ∀ i, (augment (K i)).Invariant (μ.prod unitDraw) := by
    intro i
    let := hK i
    exact (augment_reversible (K i) (hr i)).invariant
  exact orderedJointStopped P hrev h hi hD hl (P.simSequence_scoreOrder hL h hi hD hl) hH Q

theorem atomlessOrderStopped (P : Presentation S E) [NullSingletonClass (μ.map L)]
    (hL : Measurable L) (hrev : S.Reversible) (h : P.Realizes μ (scoreRank μ L) K)
    (hK : ∀ i, IsMarkovKernel (K i)) (hr : ∀ i, (K i).IsReversible μ)
    {D : Fin M.T → E → Point d × ℝ → E}
    (hD : ∀ i, Measurable (Function.uncurry (D i)))
    (hl : ∀ i, ∀ᵐ y ∂μ,
      (M.toSamplerData.proposal.prod unitDraw).map (D i y) = K i y)
    (hH : 0 ≤ H) (Q : Fin a → Stopped P H) :
    JointLimit P.targetLaw
      (fun i n ζ => (Q i).traceObserved n (orderedSequence M D (fun x y => L x < L y) n ζ))
      (fun i => P.targetCentre (Q i).comparison)
      (P.targetReportCov K (fun i => (Q i).comparison)) := by
  have hi : ∀ i, (K i).Invariant μ := by
    intro i
    let := hK i
    exact (hr i).invariant
  exact orderedJointStopped P hrev h hi hD hl (P.simSequence_score hL h hi hD hl) hH Q

end RandomRank
end ParticleReview
