module

public import ParticleRandomRankOrder

/-! # The unaugmented comparator for an atomless score law

When the score distribution has no atoms the upper rank ignores the
auxiliary variable. A single conull subset of the original space gives
both the strict comparison and all ties, including repeated positions. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.RandomRank
variable {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
  {L : E → ℝ}

def scoreRank (L : E → ℝ) (x : E) : ℝ := above μ L (L x)

def scoreGood (L : E → ℝ) : Set E := (fun x => (x,(1 / 2 : ℝ))) ⁻¹' good μ L

theorem measurable_scoreRank (hL : Measurable L) : Measurable (scoreRank μ L) :=
  (above_antitone μ L).measurable.comp hL

theorem measurableSet_scoreGood (hL : Measurable L) : MeasurableSet (scoreGood μ L) :=
  (measurableSet_good μ hL).preimage (measurable_id.prodMk measurable_const)

variable (hL : Measurable L) [NullSingletonClass (μ.map L)]

include hL in
omit [IsProbabilityMeasure μ] in
theorem atom_zero (c : ℝ) : atom μ L c = 0 := by
  have he : {y | c = L y} = L ⁻¹' {c} := by ext; simp [eq_comm]
  rw [atom, he, ← map_measureReal_apply hL (measurableSet_singleton c),
    measureReal_def, measure_singleton, ENNReal.toReal_zero]

include hL in
omit [IsProbabilityMeasure μ] in
theorem rank_eq_scoreRank (p : E × ℝ) : rank μ L p = scoreRank μ L p.1 := by
  rw [rank, atom_zero μ hL, mul_zero, add_zero, scoreRank]

include hL in
theorem scoreRank_preserving : MeasurePreserving (scoreRank μ L) μ unitDraw := by
  have he : rank μ L = scoreRank μ L ∘ Prod.fst := funext (rank_eq_scoreRank μ hL)
  have h := map_rank μ hL
  rw [he, ← Measure.map_map (measurable_scoreRank μ hL) measurable_fst,
    measurePreserving_fst.map_eq] at h
  exact ⟨measurable_scoreRank μ hL,h⟩

include hL in
theorem ae_scoreGood : ∀ᵐ x ∂μ, x ∈ scoreGood μ L := by
  have : NullSingletonClass unitDraw := by unfold unitDraw; infer_instance
  have he (c : ℚ) : ∀ᵐ x ∂μ, scoreRank μ L x ≠ above μ L c :=
    (scoreRank_preserving μ hL).quasiMeasurePreserving.ae
      (show ∀ᵐ z ∂unitDraw, z ≠ above μ L c from
        measure_eq_zero_iff_ae_notMem.mp (measure_singleton _))
  filter_upwards [ae_all_iff.mpr he] with x hx
  exact ⟨show (1 / 2 : ℝ) ∈ Ioo 0 1 by norm_num, mem_iInter.mpr
    (fun c => by change rank μ L (x,1/2) ≠ _; rw [rank_eq_scoreRank μ hL]; exact hx c)⟩

include hL in
theorem scoreRank_lt_iff {x y : E} (hx : x ∈ scoreGood μ L) (hy : y ∈ scoreGood μ L) :
    scoreRank μ L x < scoreRank μ L y ↔ L y < L x := by
  simpa only [rank_eq_scoreRank μ hL, atom_zero μ hL, lt_self_iff_false, false_and,
    and_false, or_false] using
    (rank_lt_iff μ hL (p := (x,1/2)) (q := (y,1/2)) hx hy)

include hL in
theorem scoreRank_eq_iff {x y : E} (hx : x ∈ scoreGood μ L) (hy : y ∈ scoreGood μ L) :
    scoreRank μ L x = scoreRank μ L y ↔ L x = L y := by
  simpa only [rank_eq_scoreRank μ hL, eq_self, or_true, and_true] using
    (rank_eq_iff μ hL (p := (x,1/2)) (q := (y,1/2)) hx hy)

include hL in
/-- Without a score atom, even a conull restriction cannot give a strict
uniform tie-break for every pair at a common score. -/
theorem distinct_coordinates_tie {A : Set (E × ℝ)} (hA : ∀ᵐ p ∂μ.prod unitDraw, p ∈ A) :
    ∃ (x : E) (u v : ℝ), 0 < u ∧ u < v ∧ v < 1 ∧ (x,u) ∈ A ∧ (x,v) ∈ A ∧
      rank μ L (x,u) = rank μ L (x,v) := by
  have : NullSingletonClass unitDraw := by unfold unitDraw; infer_instance
  obtain ⟨x,hx⟩ := (Measure.ae_ae_of_ae_prod hA).exists
  have hi : ∀ᵐ u ∂unitDraw, u ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  obtain ⟨u,hu,hui⟩ := (hx.and hi).exists
  have hn : ∀ᵐ v ∂unitDraw, v ≠ u := measure_eq_zero_iff_ae_notMem.mp (measure_singleton u)
  obtain ⟨v,⟨hv,hvi⟩,hne⟩ := ((hx.and hi).and hn).exists
  have he (a b : ℝ) : rank μ L (x,a) = rank μ L (x,b) := by
    rw [rank_eq_scoreRank μ hL, rank_eq_scoreRank μ hL]
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨x,v,u,hvi.1,h,hui.2,hv,hu,he _ _⟩
  · exact ⟨x,u,v,hui.1,h,hvi.2,hu,hv,he _ _⟩

end ParticleReview.RandomRank
