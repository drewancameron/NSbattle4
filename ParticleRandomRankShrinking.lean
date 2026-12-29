module

public import ParticleRandomRankPeak
public import ParticleRandomRankShrinkingOrder
public import ParticleConullShrinkingLaw

/-! # Shrinking tolerances with arbitrary score atoms

The score is positive, bounded by one and has essential supremum one.
The top may be a plateau or may never be attained. The same construction
supplies the fixed-horizon Gaussian laws and the small-tolerance estimates. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter NestedSampling
namespace ParticleReview.RandomRank
open Conull
variable {t : ℕ} {E : Type*} [MeasurableSpace E] [StandardBorelSpace E]
  (μ : Measure E) [IsProbabilityMeasure μ] {L : E → ℝ}

theorem shrinkingScore (hL : Measurable L) (hp : ∀ x, 0 < L x) (hb : ∀ x, L x ≤ 1)
    (hpeak : ∀ ε : ℝ, 0 < ε → 0 < μ.real {x | 1 - ε < L x})
    (ht : 0 < t) (K : Fin t → Kernel E E) (hK : ∀ i, IsMarkovKernel (K i))
    (hrev : ∀ i, (K i).IsReversible μ) :
    ∃ (S : RefreshSchedule (Plateau.witness t ht)) (P : Presentation S (E × ℝ)),
      P.Realizes (μ.prod unitDraw) (rank μ L) (fun i => augment (K i)) ∧ S.Reversible ∧
      P.Laws (fun i => augment (K i)) ∧
      let g := scorePayoff P hL hp (unitBound hp hb)
      let Z := ∫ x, L x ∂μ
      ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ p : ℕ, 0 < p →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
          (P.targetLaw n).real {ζ | ∃ δ : ℝ, 0 < δ ∧ δ < η ∧
            let k := g.index δ n ζ
            (ε ≤ |remainingWeight n k / δ - Z| ∨
             ε ≤ |(k : ℝ) / population n + Real.log δ + Real.log Z| ∨
             ε ≤ |g.observed δ (L ∘ Prod.fst) n ζ - Z|)} ≤ C / Real.sqrt (population n)^p := by
  obtain ⟨S,P,h,hS,hf⟩ := scoreCLT μ hL ht K hK hrev
  refine ⟨S,P,h,hS,hf,?_⟩
  intro g Z ε he
  have hi : ∀ i, (augment (K i)).Invariant (μ.prod unitDraw) := by
    intro i
    let := hK i
    exact (augment_reversible (K i) (hrev i)).invariant
  have hz : (∫ y, g.value y ∂P.prior) = Z := by
    rw [h.1]
    exact payoff_integral μ hL
  rw [← hz]
  exact g.shrinking_bound hS (fun y => hb y.1) (peak_cut P h hpeak)
    (dead_le_ae P hL hp hb h hi) he

end ParticleReview.RandomRank
