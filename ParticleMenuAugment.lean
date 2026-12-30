module

public import ParticleMenuNative
public import ParticleAdaptiveZeroSupport

/-! # Menus of target moves on a prior with arbitrary score atoms

One encoding of the smooth plane serves a whole menu of prior-reversible
target schedules. Each state carries a persistent uniform coordinate, which
fixes its position inside the rank interval of its score level. Every
attempt of every menu entry draws a fresh independent coordinate with the
proposed state, including on diagonal moves, and a rejection keeps the
current pair. When the score law has no atoms the original state space
already has a uniform rank and no coordinate is added.

For a nonnegative score the states of positive score are, up to a null set
of the augmented prior, the strict rank cut at the mass of the positive set.
This statement concerns the augmented prior alone. It does not mention a
lift, a selector, or the event that a finite cloud meets the positive set. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
namespace ParticleReview.Menu
open Conull

variable {d t : ℕ} {E : Type*} [MeasurableSpace E] {ι : Type}

section Rank
variable (π : Measure E) [IsProbabilityMeasure π] {L : E → ℝ}

/-- For a measurable nonnegative score with arbitrary atoms, almost every
augmented state has positive score exactly when its randomized rank lies
strictly below the mass of the positive set. A zero plateau of any mass,
including zero and one, is allowed. -/
theorem positive_rank_iff (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) :
    ∀ᵐ x ∂π.prod unitDraw,
      0 < L x.1 ↔ RandomRank.rank π L x < (π {y | 0 < L y}).toReal := by
  have : NullSingletonClass unitDraw := by unfold unitDraw; infer_instance
  have hne : ∀ᵐ p ∂π.prod unitDraw, RandomRank.rank π L p ≠ (π {y | 0 < L y}).toReal :=
    (RandomRank.rank_preserving π hL).quasiMeasurePreserving.ae
      (show ∀ᵐ z ∂unitDraw, z ≠ (π {y | 0 < L y}).toReal from
        measure_eq_zero_iff_ae_notMem.mp (measure_singleton _))
  filter_upwards [RandomRank.ae_coordinate π, hne] with p hp hn
  have hb := RandomRank.rank_bounds π hL p (Ioo_subset_Icc_self hp)
  constructor
  · intro h
    have hle : RandomRank.rank π L p ≤ (π {y | 0 < L y}).toReal := by
      rw [← above_zero_eq π L]
      exact hb.2.trans (RandomRank.atLeast_le_above π L h)
    exact lt_of_le_of_ne hle hn
  · intro hlt
    by_contra h
    have hz : L p.1 = 0 := le_antisymm (not_lt.mp h) (h0 _)
    rw [hz, above_zero_eq π L] at hb
    exact hlt.not_ge hb.1

/-- The complementary form: the zero plateau is the closed upper rank cut. -/
theorem zero_rank_iff (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) :
    ∀ᵐ x ∂π.prod unitDraw,
      L x.1 = 0 ↔ (π {y | 0 < L y}).toReal ≤ RandomRank.rank π L x := by
  filter_upwards [positive_rank_iff π hL h0] with p hp
  rw [← not_lt, ← hp, not_lt]
  exact ⟨fun hz => hz.le, fun hz => le_antisymm hz (h0 _)⟩

/-- The positive set of the score and the strict rank cut agree up to a null
set of the augmented prior. -/
theorem positive_ae_eq_rank_cut (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) :
    {x : E × ℝ | 0 < L x.1} =ᵐ[π.prod unitDraw]
      {x | RandomRank.rank π L x < (π {y | 0 < L y}).toReal} := by
  filter_upwards [positive_rank_iff π hL h0] with p hp
  exact propext hp

/-- Without score atoms the same cut holds on the original state space. The
zero set is then null, so the cut level is one. -/
theorem positive_scoreRank_iff (hL : Measurable L) [NullSingletonClass (π.map L)]
    (h0 : ∀ x, 0 ≤ L x) :
    ∀ᵐ x ∂π, 0 < L x ↔ RandomRank.scoreRank π L x < (π {y | 0 < L y}).toReal := by
  have : NullSingletonClass unitDraw := by unfold unitDraw; infer_instance
  have hne : ∀ᵐ x ∂π, RandomRank.scoreRank π L x ≠ (π {y | 0 < L y}).toReal :=
    (RandomRank.scoreRank_preserving π hL).quasiMeasurePreserving.ae
      (show ∀ᵐ z ∂unitDraw, z ≠ (π {y | 0 < L y}).toReal from
        measure_eq_zero_iff_ae_notMem.mp (measure_singleton _))
  filter_upwards [hne] with x hn
  constructor
  · intro h
    have hle : RandomRank.scoreRank π L x ≤ (π {y | 0 < L y}).toReal := by
      rw [← above_zero_eq π L]
      exact RandomRank.above_antitone π L h.le
    exact lt_of_le_of_ne hle hn
  · intro hlt
    by_contra h
    have hz : L x = 0 := le_antisymm (not_lt.mp h) (h0 _)
    rw [RandomRank.scoreRank, hz, above_zero_eq π L] at hlt
    exact lt_irrefl _ hlt

end Rank

section Existence
variable [StandardBorelSpace E] (π : Measure E) [IsProbabilityMeasure π] {L : E → ℝ}

/-- One encoding of the smooth plane lifts a whole menu of prior-reversible
target schedules for an arbitrary measurable score. Each attempt of each
menu entry draws a fresh independent uniform coordinate, including on
diagonal moves, and a rejection retains the current pair. No atom
hypothesis, irreducibility assumption or restriction on the index type is
imposed. -/
theorem scoreLift (hL : Measurable L) (ht : 0 < t) (K : ι → Fin t → Kernel E E)
    (hK : ∀ i j, IsMarkovKernel (K i j)) (hrev : ∀ i j, (K i j).IsReversible π) :
    Nonempty (Lift (Plateau.witness t ht) (π.prod unitDraw) (RandomRank.rank π L)
      (fun i j => RandomRank.augment (K i j))) := by
  apply exists_lift _ (plane_uniform ht) _ _ (RandomRank.measurable_rank π hL)
    (RandomRank.map_rank π hL)
  · intro i j
    let := hK i j
    infer_instance
  · intro i j
    let := hK i j
    exact RandomRank.augment_reversible (K i j) (hrev i j)

/-- If the score law is atomless the menu lifts on the original state space
with the unaugmented upper rank and the original kernels. -/
theorem atomlessLift (hL : Measurable L) [NullSingletonClass (π.map L)]
    (ht : 0 < t) (K : ι → Fin t → Kernel E E)
    (hK : ∀ i j, IsMarkovKernel (K i j)) (hrev : ∀ i j, (K i j).IsReversible π) :
    Nonempty (Lift (Plateau.witness t ht) π (RandomRank.scoreRank π L) K) :=
  exists_lift _ (plane_uniform ht) π _ (RandomRank.measurable_scoreRank π hL)
    (RandomRank.scoreRank_preserving π hL).map_eq K hK hrev

end Existence

namespace Lift
variable {M : Model d} (π : Measure E) [IsProbabilityMeasure π] {L : E → ℝ}

/-- Under any lift of an augmented menu, prior-almost every smooth point
encodes a state of positive score exactly when its mass lies strictly below
the mass of the positive set. The exceptional null set depends on the lift. -/
theorem positive_iff_mass_augmented {K : ι → Fin M.T → Kernel (E × ℝ) (E × ℝ)}
    (D : Lift M (π.prod unitDraw) (RandomRank.rank π L) K)
    (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) :
    ∀ᵐ x ∂M.prior, 0 < L (D.encode x).1 ↔ M.mass x < (π {y | 0 < L y}).toReal := by
  have h : ∀ᵐ y ∂M.prior.map D.encode,
      0 < L y.1 ↔ RandomRank.rank π L y < (π {y | 0 < L y}).toReal := by
    rw [D.map_prior]
    exact positive_rank_iff π hL h0
  filter_upwards [ae_of_ae_map D.measurable_encode.aemeasurable h, D.rank_encode] with x hx hr
  rw [hx, hr]

/-- The atomless version on the original state space. -/
theorem positive_iff_mass_atomless {K : ι → Fin M.T → Kernel E E}
    (D : Lift M π (RandomRank.scoreRank π L) K)
    (hL : Measurable L) [NullSingletonClass (π.map L)] (h0 : ∀ x, 0 ≤ L x) :
    ∀ᵐ x ∂M.prior, 0 < L (D.encode x) ↔ M.mass x < (π {y | 0 < L y}).toReal := by
  have h : ∀ᵐ y ∂M.prior.map D.encode,
      0 < L y ↔ RandomRank.scoreRank π L y < (π {y | 0 < L y}).toReal := by
    rw [D.map_prior]
    exact positive_scoreRank_iff π hL h0
  filter_upwards [ae_of_ae_map D.measurable_encode.aemeasurable h, D.rank_encode] with x hx hr
  rw [hx, hr]

end Lift
end ParticleReview.Menu
