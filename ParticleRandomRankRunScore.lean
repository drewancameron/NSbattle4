module

public import ParticleRandomRankRunOrder
public import ParticleRandomRankAtomless

/-! # Selection by the original score on the entire trajectory

A tied score uses the auxiliary coordinate exactly on a level of positive
mass. On purely atomic scores this reduces to lexicographic order.
For atomless scores the unaugmented trajectory uses the score alone. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
namespace ParticleReview

namespace RandomRank
variable {E : Type*}

/-- Higher scores win. On score atoms a smaller coordinate wins. -/
def scoreOrder [MeasurableSpace E] (μ : Measure E) (L : E → ℝ) (p q : E × ℝ) : Prop :=
  L p.1 < L q.1 ∨ (L q.1 = L p.1 ∧ 0 < atom μ L (L q.1) ∧ q.2 < p.2)

/-- Break every score tie by comparing the auxiliary coordinates. -/
def lexOrder (L : E → ℝ) (p q : E × ℝ) : Prop :=
  L p.1 < L q.1 ∨ (L q.1 = L p.1 ∧ q.2 < p.2)

end RandomRank

open RandomRank
namespace Conull.Presentation
variable {d : ℕ} {M : Model d} {S : RefreshSchedule M} {E : Type*} [MeasurableSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ] {L : E → ℝ}

section Augmented
variable (P : Presentation S (E × ℝ)) {K : Fin M.T → Kernel (E × ℝ) (E × ℝ)}
  {D : Fin M.T → (E × ℝ) → Point d × ℝ → E × ℝ}

theorem simSequence_scoreOrder (hL : Measurable L)
    (h : P.Realizes (μ.prod unitDraw) (RandomRank.rank μ L) K)
    (hinv : ∀ i, (K i).Invariant (μ.prod unitDraw))
    (hD : ∀ i, Measurable (Function.uncurry (D i)))
    (hl : ∀ i, ∀ᵐ y ∂μ.prod unitDraw,
      (M.toSamplerData.proposal.prod unitDraw).map (D i y) = K i y) (n : ℕ) :
    P.simSequence D n =ᵐ[P.targetLaw n] orderedSequence M D (scoreOrder μ L) n :=
  P.simSequence_ordered h hinv hD hl (ae_good μ hL) (scoreOrder μ L)
    (fun _ hx _ hy => (rank_lt_iff μ hL hy hx).symm) n

theorem simSequence_lexOrder (hL : Measurable L)
    (ha : ∀ᵐ x ∂μ, 0 < atom μ L (L x))
    (h : P.Realizes (μ.prod unitDraw) (RandomRank.rank μ L) K)
    (hinv : ∀ i, (K i).Invariant (μ.prod unitDraw))
    (hD : ∀ i, Measurable (Function.uncurry (D i)))
    (hl : ∀ i, ∀ᵐ y ∂μ.prod unitDraw,
      (M.toSamplerData.proposal.prod unitDraw).map (D i y) = K i y) (n : ℕ) :
    P.simSequence D n =ᵐ[P.targetLaw n] orderedSequence M D (lexOrder L) n := by
  have hb : ∀ᵐ p ∂μ.prod unitDraw, p ∈ good μ L ∩ {q | 0 < atom μ L (L q.1)} :=
    (ae_good μ hL).and (measurePreserving_fst.quasiMeasurePreserving.ae ha)
  apply P.simSequence_ordered h hinv hD hl hb
  intro p hp q hq
  have hq' : 0 < atom μ L (L q.1) := hq.2
  simp only [lexOrder, rank_lt_iff μ hL hq.1 hp.1, hq', true_and]

end Augmented

theorem simSequence_score (P : Presentation S E) [NullSingletonClass (μ.map L)]
    {K : Fin M.T → Kernel E E} {D : Fin M.T → E → Point d × ℝ → E}
    (hL : Measurable L) (h : P.Realizes μ (scoreRank μ L) K)
    (hinv : ∀ i, (K i).Invariant μ)
    (hD : ∀ i, Measurable (Function.uncurry (D i)))
    (hl : ∀ i, ∀ᵐ y ∂μ, (M.toSamplerData.proposal.prod unitDraw).map (D i y) = K i y)
    (n : ℕ) :
    P.simSequence D n =ᵐ[P.targetLaw n] orderedSequence M D (fun x y => L x < L y) n :=
  P.simSequence_ordered h hinv hD hl (ae_scoreGood μ hL) (fun x y => L x < L y)
    (fun _ hx _ hy => (scoreRank_lt_iff μ hL hy hx).symm) n

end Conull.Presentation
end ParticleReview
