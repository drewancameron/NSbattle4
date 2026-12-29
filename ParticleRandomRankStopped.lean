module

public import ParticleRandomRankEvidence
public import ParticleConullStopScalar

/-! # First strict evidence stop with the original score

The synthetic rank determines comparison. The original score determines
both sides of the stopping rule, the total and the evidence centre. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview.RandomRank
open Conull
variable {d t : ℕ} {M : Model d} {S : RefreshSchedule M} {E : Type*}
  [MeasurableSpace E] {L : E → ℝ}

def scorePayoff (P : Presentation S (E × ℝ)) (hL : Measurable L)
    (hp : ∀ x, 0 < L x) (hb : ∃ C : ℝ, ∀ x, |L x| ≤ C) : Payoff P :=
  ⟨L ∘ Prod.fst,hL.comp measurable_fst,fun y => hp y.1,⟨hb.choose,fun y => hb.choose_spec y.1⟩⟩

variable [StandardBorelSpace E] (μ : Measure E) [IsProbabilityMeasure μ]

theorem stoppedScoreCLT (hL : Measurable L)
    (hp : ∀ x, 0 < L x) (hb : ∃ C : ℝ, ∀ x, |L x| ≤ C)
    (ht : 0 < t) (K : Fin t → Kernel E E) (hK : ∀ i, IsMarkovKernel (K i))
    (hrev : ∀ i, (K i).IsReversible μ) :
    ∃ (S : RefreshSchedule (Plateau.witness t ht)) (P : Presentation S (E × ℝ)),
      P.Realizes (μ.prod unitDraw) (rank μ L) (fun i => augment (K i)) ∧ S.Reversible ∧
      ∀ {δ : ℝ}, 0 < δ →
      let g := scorePayoff P hL hp hb
      let z := ∫ x, L x ∂μ
      let Y := g.observed δ (L ∘ Prod.fst)
      ∃ s : ℝ, 0 < s ∧ g.gapCentre δ s = 0 ∧
        (∀ v : ℝ, 0 < v → g.gapCentre δ v = 0 → v = s) ∧
        (∀ n, ∀ᵐ ζ ∂P.targetLaw n, g.clears δ n ζ (g.index δ n ζ) ∧
          ∀ k < g.index δ n ζ, ¬ g.clears δ n ζ k) ∧
        (∀ ε : ℝ, 0 < ε → Tendsto (fun n => P.targetLaw n
          {ζ | ε ≤ |(g.index δ n ζ : ℝ) / population n - s|}) atTop (𝓝 0)) ∧
        let v := P.targetTotalCov (fun i => augment (K i)) s (L ∘ Prod.fst) s (L ∘ Prod.fst)
        0 ≤ v ∧
        TendstoInDistribution (fun n ζ => Real.sqrt (population n) * (Y n ζ - z))
          atTop id P.targetLaw (gaussianReal 0 v.toNNReal) ∧
        Tendsto (fun n => Real.sqrt (population n) * ((∫ ζ, Y n ζ ∂P.targetLaw n) - z))
          atTop (𝓝 0) ∧
        Tendsto (fun n => population n * variance (Y n) (P.targetLaw n)) atTop (𝓝 v) := by
  obtain ⟨S,P,h,hS,_⟩ := scoreCLT μ hL ht K hK hrev
  refine ⟨S,P,h,hS,?_⟩
  intro δ hδ
  have he : (∫ y, (scorePayoff P hL hp hb).value y ∂P.prior) = ∫ x, L x ∂μ := by
    rw [h.1]
    exact payoff_integral μ hL
  rw [← he]
  exact (scorePayoff P hL hp hb).stoppedEvidenceCLT hS h hδ

end ParticleReview.RandomRank
