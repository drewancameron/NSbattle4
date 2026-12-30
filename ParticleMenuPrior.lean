module

public import ParticleMenuStop
public import ParticleMenuAugment

/-! # Target-space inference for finite menus on standard Borel priors

The representation is chosen before the clock, selector, tolerance or
reported marks. For atomic scores an attempt proposes a fresh uniform
along with its state. Rejection keeps the current pair. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Menu
variable {d m : ℕ} {M : Model d} {E : Type*} [MeasurableSpace E]
    {ι : Type} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- All positive tolerances and all grid-stable clocks for the same lift. -/
def Lift.Inference {π : Measure E} [IsProbabilityMeasure π] {z : E → ℝ}
    {K : ι → Fin M.T → Kernel E E} (D : Lift M π z K) (L : E → ℝ) : Prop :=
  ∀ {i : ℝ → ι}, Measurable i → GridStable i →
    ∀ {δ : ℝ}, 0 < δ → ∃ t, D.Stopped L i δ t

variable [StandardBorelSpace E] (π : Measure E) [IsProbabilityMeasure π] {L : E → ℝ}

/-- With atoms or structural zeros, start with the whole product prior.
The fitted selector observes the target states and their carried tie marks. -/
theorem scoreCLT (hL : Measurable L) (h0 : ∀ y, 0 ≤ L y)
    (hb : ∃ B : ℝ, ∀ y, |L y| ≤ B) (ha : 0 < (π {y | 0 < L y}).toReal)
    (ht : 0 < m) (K : ι → Fin m → Kernel E E) (hK : ∀ i j, IsMarkovKernel (K i j))
    (hrev : ∀ i j, (K i j).IsReversible π) :
    ∃ D : Lift (Plateau.witness m ht) (π.prod unitDraw) (RandomRank.rank π L)
      (fun i j => RandomRank.augment (K i j)), D.Inference (fun p => L p.1) := by
  obtain ⟨D⟩ := scoreLift π hL ht K hK hrev
  obtain ⟨B,hb⟩ := hb
  refine ⟨D,?_⟩
  intro i hi hg δ hδ
  exact D.stopped (RandomRank.measurable_rank π hL) (hL.comp measurable_fst)
    (fun y => h0 _) (B := B) (fun y => hb _) ha measureReal_le_one
    (positive_rank_iff π hL h0) hi hg hδ

/-- Atomless scores use just the original target state space. -/
theorem atomlessCLT (hL : Measurable L) [NullSingletonClass (π.map L)]
    (h0 : ∀ y, 0 ≤ L y) (hb : ∃ B : ℝ, ∀ y, |L y| ≤ B)
    (ht : 0 < m) (K : ι → Fin m → Kernel E E) (hK : ∀ i j, IsMarkovKernel (K i j))
    (hrev : ∀ i j, (K i j).IsReversible π) :
    ∃ D : Lift (Plateau.witness m ht) π (RandomRank.scoreRank π L) K, D.Inference L := by
  obtain ⟨D⟩ := atomlessLift π hL ht K hK hrev
  obtain ⟨B,hb⟩ := hb
  have hz : ∀ᵐ y ∂π, 0 < L y := by
    have hn : ∀ᵐ y ∂π.map L, y ≠ 0 := measure_eq_zero_iff_ae_notMem.mp (measure_singleton _)
    filter_upwards [ae_of_ae_map hL.aemeasurable hn] with y hy
    exact lt_of_le_of_ne (h0 y) (Ne.symm hy)
  have ha : 0 < (π {y | 0 < L y}).toReal := by
    rw [(mem_ae_iff_prob_eq_one (measurableSet_lt measurable_const hL)).mp hz, ENNReal.toReal_one]
    exact zero_lt_one
  refine ⟨D,?_⟩
  intro i hi hg δ hδ
  exact D.stopped (RandomRank.measurable_scoreRank π hL) hL h0 hb ha measureReal_le_one
    (positive_scoreRank_iff π hL h0) hi hg hδ

end ParticleReview.Menu
