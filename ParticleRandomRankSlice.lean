module

public import ParticleRandomRank

/-! # Taking a fraction of one score atom

The slice consists of every higher score and the first s-fraction of the
tie at c. At its upper rank it contains the strict cut and is contained
in the closed cut. Both inclusions hold even when c has no atom. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.RandomRank
variable {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
  {L : E → ℝ}

def slice (L : E → ℝ) (c s : ℝ) : Set (E × ℝ) :=
  ({x | c < L x} ×ˢ univ) ∪ ({x | c = L x} ×ˢ Iic s)

theorem unit_mass_Iic {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : unitDraw.real (Iic s) = s := by
  rw [unitDraw, ← measureReal_congr Iio_ae_eq_Iic, measureReal_def,
    Measure.restrict_apply measurableSet_Iio, Iio_inter_Ioo,
    min_eq_left hs.2, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hs.1]

theorem slice_mass (hL : Measurable L) (c : ℝ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    (μ.prod unitDraw).real (slice L c s) = above μ L c + s * atom μ L c := by
  have hd : Disjoint ({x | c < L x} ×ˢ (univ : Set ℝ)) ({x | c = L x} ×ˢ Iic s) :=
    disjoint_left.mpr fun _ h e => (ne_of_lt h.1) e.1
  rw [slice, measureReal_union hd ((measurableSet_eq_fun measurable_const hL).prod measurableSet_Iic),
    measureReal_prod_prod, measureReal_prod_prod, probReal_univ, mul_one,
    unit_mass_Iic hs, mul_comm s]
  rfl

theorem mem_slice_of_rank_lt (hL : Measurable L) {c s : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    {p : E × ℝ} (hu : p.2 ∈ Icc (0:ℝ) 1)
    (h : rank μ L p < above μ L c + s * atom μ L c) : p ∈ slice L c s := by
  have ha : 0 ≤ atom μ L c := measureReal_nonneg
  rcases lt_trichotomy c (L p.1) with hlt|he|hgt
  · exact Or.inl ⟨hlt, mem_univ _⟩
  · refine Or.inr ⟨he, le_of_not_gt fun hsu => h.not_ge ?_⟩
    rw [rank, ← he]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_of_lt hsu) ha)
  · exfalso
    apply h.not_ge
    calc
      _ ≤ above μ L c + atom μ L c := add_le_add le_rfl (mul_le_of_le_one_left ha hs.2)
      _ = atLeast μ L c := above_add_atom μ hL c
      _ ≤ rank μ L p := (atLeast_le_above μ L hgt).trans (rank_bounds μ hL p hu).1

theorem rank_le_of_mem_slice (hL : Measurable L) {c s : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    {p : E × ℝ} (hu : p.2 ∈ Icc (0:ℝ) 1) (h : p ∈ slice L c s) :
    rank μ L p ≤ above μ L c + s * atom μ L c := by
  have ha : 0 ≤ atom μ L c := measureReal_nonneg
  rcases h with ⟨hlt,_⟩|⟨he,hu'⟩
  · exact ((rank_bounds μ hL p hu).2.trans (atLeast_le_above μ L hlt)).trans
      (le_add_of_nonneg_right (mul_nonneg hs.1 ha))
  · change c = L p.1 at he
    rw [rank, ← he]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hu' ha)

/-- The two comparisons are on the same product space. -/
theorem slice_bounds (hL : Measurable L) (c : ℝ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    let t := above μ L c + s * atom μ L c
    (μ.prod unitDraw).real {p | rank μ L p < t} ≤ t ∧
      t ≤ (μ.prod unitDraw).real {p | rank μ L p ≤ t} := by
  intro t
  have hmass : (μ.prod unitDraw).real (slice L c s) = t := slice_mass μ hL c hs
  constructor
  · refine le_trans ?_ hmass.le
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [ae_coordinate μ] with p hp
    exact fun h => mem_slice_of_rank_lt μ hL hs ⟨hp.1.le,hp.2.le⟩ h
  · refine le_trans hmass.ge ?_
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [ae_coordinate μ] with p hp
    exact fun h => rank_le_of_mem_slice μ hL hs ⟨hp.1.le,hp.2.le⟩ h

end ParticleReview.RandomRank
