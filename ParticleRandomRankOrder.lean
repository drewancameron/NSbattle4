module

public import ParticleRandomRankLaw

/-! # Pointwise score comparison on one conull set

A gap between two scores contains a rational. Equality of their ranks
would force that common rank to equal the strict upper mass at the
rational. Removing these countably many ranks works for all pairs in the
remaining set, including dependent pairs and copies. The auxiliary
coordinate orders equal scores exactly at positive-mass levels. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.RandomRank
variable {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
  {L : E → ℝ}

def good (L : E → ℝ) : Set (E × ℝ) :=
  {p | p.2 ∈ Ioo (0:ℝ) 1} ∩ ⋂ c : ℚ, {p | rank μ L p ≠ above μ L c}

theorem measurableSet_good (hL : Measurable L) : MeasurableSet (good μ L) :=
  (measurable_snd measurableSet_Ioo).inter (MeasurableSet.iInter fun _ =>
    (measurableSet_eq_fun (measurable_rank μ hL) measurable_const).compl)

theorem ae_good (hL : Measurable L) : ∀ᵐ p ∂μ.prod unitDraw, p ∈ good μ L := by
  have : NullSingletonClass unitDraw := by unfold unitDraw; infer_instance
  have he (c : ℚ) : ∀ᵐ p ∂μ.prod unitDraw, rank μ L p ≠ above μ L c :=
    (rank_preserving μ hL).quasiMeasurePreserving.ae
      (show ∀ᵐ z ∂unitDraw, z ≠ above μ L c from
        measure_eq_zero_iff_ae_notMem.mp (measure_singleton _))
  filter_upwards [ae_coordinate μ, ae_all_iff.mpr he] with p hp hc
  exact ⟨hp, mem_iInter.mpr hc⟩

theorem rank_lt_of_score_lt (hL : Measurable L) {p q : E × ℝ}
    (hp : p ∈ good μ L) (hq : q ∈ good μ L) (h : L q.1 < L p.1) :
    rank μ L p < rank μ L q := by
  obtain ⟨c,h₁,h₂⟩ := exists_rat_btwn h
  have hpc : rank μ L p ≤ above μ L c :=
    (rank_bounds μ hL p (Ioo_subset_Icc_self hp.1)).2.trans (atLeast_le_above μ L h₂)
  have hcq : above μ L c ≤ rank μ L q :=
    (above_antitone μ L h₁.le).trans (rank_bounds μ hL q (Ioo_subset_Icc_self hq.1)).1
  exact (hpc.lt_of_ne (mem_iInter.mp hp.2 c)).trans_le hcq

/-- A strict rank comparison, with larger scores first and smaller uniforms
first on a score atom. -/
theorem rank_lt_iff (hL : Measurable L) {p q : E × ℝ}
    (hp : p ∈ good μ L) (hq : q ∈ good μ L) :
    rank μ L p < rank μ L q ↔
      L q.1 < L p.1 ∨ (L p.1 = L q.1 ∧ 0 < atom μ L (L p.1) ∧ p.2 < q.2) := by
  rcases lt_trichotomy (L p.1) (L q.1) with h|h|h
  · simp only [(rank_lt_of_score_lt μ hL hq hp h).not_gt, h.not_gt, h.ne, false_and, or_false]
  · rw [rank, rank, ← h, add_lt_add_iff_left]
    have ha : 0 ≤ atom μ L (L p.1) := measureReal_nonneg
    rcases ha.eq_or_lt with he|he
    · simp [← he]
    · simp [he, mul_lt_mul_iff_left₀ he]
  · exact iff_of_true (rank_lt_of_score_lt μ hL hp hq h) (.inl h)

/-- Equal scores on a null level have a tie for every auxiliary coordinate.
On a positive-mass level equality also requires equal coordinates. -/
theorem rank_eq_iff (hL : Measurable L) {p q : E × ℝ}
    (hp : p ∈ good μ L) (hq : q ∈ good μ L) :
    rank μ L p = rank μ L q ↔
      L p.1 = L q.1 ∧ (atom μ L (L p.1) = 0 ∨ p.2 = q.2) := by
  rcases lt_trichotomy (L p.1) (L q.1) with h|h|h
  · simp [(rank_lt_of_score_lt μ hL hq hp h).ne', h.ne]
  · rw [rank, rank, ← h, add_right_inj, mul_eq_mul_right_iff]
    simp [or_comm]
  · simp [(rank_lt_of_score_lt μ hL hp hq h).ne, h.ne']

end ParticleReview.RandomRank
