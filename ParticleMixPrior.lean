module

public import ParticleMixFeature
public import ParticleMixAugment
public import ParticleMenuReports
public import ParticleMixDeadline

/-! # Stopped inference for continuous mixtures on the physical prior

The two families of attempted moves are fixed before fitting. The same
lift works for every continuous function of a finite vector of bounded
survivor means. At event k+1 the weight is frozen before the parent draw.
Each attempt gets its own independent branch coin. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview
open Menu
variable {d m r : ℕ} {M : Model d} {E : Type*} [MeasurableSpace E]

namespace Menu.Lift
variable {π : Measure E} {z L : E → ℝ} {K : Bool → Fin M.T → Kernel E E}
    (D : Lift M π z K)

instance mixedControlled : D.mixed.Controlled where
  moments C H hH := by
    obtain ⟨U,hsel⟩ := D.mix_inputs C H
    exact (D.mixed.rule C).menu_recordCut_moments _ U hsel hH

theorem mix_common_of_reference [MeasurableEq E] {i : ℝ → Mix.Weight}
    (hi : Measurable i) (href : D.TracksWeight (clock E i) i) :
    D.mixed.Common (fun C => D.TracksWeight C i) :=
  ⟨D.mixOracle i hi, ⟨clock E i,href⟩, fun _ h => h.follows hi⟩

theorem mix_common [MeasurableEq E] {i : ℝ → Mix.Weight} (hi : Continuous i) :
    D.mixed.Common (fun C => D.TracksWeight C i) :=
  D.mix_common_of_reference hi.measurable (D.clock_tracksWeight hi)

variable [IsProbabilityMeasure π]

/-- The reports are computed on the target trajectory. The criterion
uses convergence in probability of the weight itself at almost every time. -/
abbrev MixStopped (L : E → ℝ) (i : ℝ → Mix.Weight) (δ t : ℝ) : Prop :=
  D.mixed.Stopped L i δ t (fun C => D.TracksWeight C i)

def MixInference (L : E → ℝ) : Prop :=
  ∀ {i : ℝ → Mix.Weight}, Measurable i → D.TracksWeight (clock E i) i →
    ∀ {δ : ℝ}, 0 < δ → ∃ t, D.MixStopped L i δ t

structure MixComparison (L : E → ℝ) (C : Selector E Mix.Weight) (i : ℝ → Mix.Weight) : Prop where
  continuous : Continuous i
  fitted : D.TracksWeight C i
  reference : D.TracksWeight (clock E i) i
  stopped : ∀ {δ : ℝ}, 0 < δ → ∃ t, D.MixStopped L i δ t

variable [MeasurableEq E]

theorem mixInference (hL : Measurable L) (h0 : ∀ y, 0 ≤ L y)
    {B a : ℝ} (hb : ∀ y, |L y| ≤ B) (ha : 0 < a) (ha1 : a ≤ 1)
    (hs : ∀ᵐ y ∂π, 0 < L y ↔ z y < a) : D.MixInference L := by
  intro i hi href δ hδ
  exact D.mixed.stopped_of_common D.measurable_rank hL h0 hb ha ha1 hs i
    (D.mix_common_of_reference hi href) hδ

variable {D}

omit [MeasurableEq E] in
theorem MixInference.continuous (h : D.MixInference L) {i : ℝ → Mix.Weight} (hi : Continuous i) :
    ∀ {δ : ℝ}, 0 < δ → ∃ t, D.MixStopped L i δ t :=
  h hi.measurable (D.clock_tracksWeight hi)

/-- No exceptional thresholds or nondegeneracy of the feature vector are required. -/
theorem MixInference.compare (h : D.MixInference L) {f : Fin r → E → ℝ}
    {g : (Fin r → ℝ) → Mix.Weight} (hf : ∀ j, Measurable (f j))
    (bf : ∀ j, ∃ B : ℝ, ∀ y, |f j y| ≤ B) (hg : Continuous g) :
    D.MixComparison L (Mix.fit z D.measurable_rank f hf g hg) (Mix.value π z f g) := by
  have hi := D.continuous_value hf bf hg
  exact ⟨hi,D.fit_tracksWeight D.measurable_rank hf bf hg,D.clock_tracksWeight hi,h.continuous hi⟩

end Menu.Lift

namespace Mix
variable [StandardBorelSpace E] (π : Measure E) [IsProbabilityMeasure π] {L : E → ℝ}

/-- Use the entire prior, including zero scores. The fresh carried coordinate
is independent of each proposed target point, including on diagonal moves.
Compose the features with Prod.fst for a fit using physical coordinates
only. The original reports use Stopped.evidence_original and
Stopped.posterior_original. -/
theorem scoreCLT (hL : Measurable L) (h0 : ∀ y, 0 ≤ L y)
    (hb : ∃ B : ℝ, ∀ y, |L y| ≤ B) (ha : 0 < (π {y | 0 < L y}).toReal)
    (ht : 0 < m) (K : Bool → Fin m → Kernel E E) (hK : ∀ i j, IsMarkovKernel (K i j))
    (hrev : ∀ i j, (K i j).IsReversible π) :
    ∃ D : Lift (Plateau.witness m ht) (π.prod unitDraw) (RandomRank.rank π L)
      (fun i j => RandomRank.augment (K i j)), D.MixInference (fun p => L p.1) := by
  obtain ⟨D⟩ := scoreLift π hL ht K hK hrev
  obtain ⟨B,hb⟩ := hb
  exact ⟨D,D.mixInference (hL.comp measurable_fst) (fun _ => h0 _) (B := B)
    (fun _ => hb _) ha measureReal_le_one (positive_rank_iff π hL h0)⟩

/-- With an atomless score the sampler needs just the original target space. -/
theorem atomlessCLT (hL : Measurable L) [NullSingletonClass (π.map L)]
    (h0 : ∀ y, 0 ≤ L y) (hb : ∃ B : ℝ, ∀ y, |L y| ≤ B)
    (ht : 0 < m) (K : Bool → Fin m → Kernel E E) (hK : ∀ i j, IsMarkovKernel (K i j))
    (hrev : ∀ i j, (K i j).IsReversible π) :
    ∃ D : Lift (Plateau.witness m ht) π (RandomRank.scoreRank π L) K, D.MixInference L := by
  obtain ⟨D⟩ := atomlessLift π hL ht K hK hrev
  obtain ⟨B,hb⟩ := hb
  have hz : ∀ᵐ y ∂π, 0 < L y := by
    have hn : ∀ᵐ y ∂π.map L, y ≠ 0 := measure_eq_zero_iff_ae_notMem.mp (measure_singleton _)
    filter_upwards [ae_of_ae_map hL.aemeasurable hn] with y hy
    exact lt_of_le_of_ne (h0 y) (Ne.symm hy)
  have ha : 0 < (π {y | 0 < L y}).toReal := by
    rw [(mem_ae_iff_prob_eq_one (measurableSet_lt measurable_const hL)).mp hz, ENNReal.toReal_one]
    exact zero_lt_one
  exact ⟨D,D.mixInference hL h0 hb ha measureReal_le_one (positive_scoreRank_iff π hL h0)⟩

end Mix
end ParticleReview
