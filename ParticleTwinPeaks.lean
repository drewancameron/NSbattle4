module

public import ParticleRandomRankCLT

/-! # A uniform interval prior with two unequal likelihood peaks

The two triangular peaks have heights six and five. The likelihood is
extended to the whole line to give a positive bounded payoff at every seed.
The constant part of this extension never meets the prior interval. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
namespace ParticleReview.TwinPeaks

def score (x : ℝ) : ℝ := max 1 (max (6 - |8*x-2|) (5 - |8*x-6|))

theorem continuous_score : Continuous score := by unfold score; fun_prop

theorem measurable_score : Measurable score := continuous_score.measurable

theorem score_pos (x : ℝ) : 0 < score x := zero_lt_one.trans_le (le_max_left _ _)

theorem score_le (x : ℝ) : score x ≤ 6 := by
  exact max_le (by norm_num) (max_le (sub_le_self _ (abs_nonneg _))
    ((sub_le_self _ (abs_nonneg _)).trans (by norm_num)))

theorem score_bound : ∃ C : ℝ, ∀ x, |score x| ≤ C :=
  ⟨6, fun x => by rw [abs_of_pos (score_pos x)]; exact score_le x⟩

theorem score_memLp (p : ENNReal) : MemLp score p unitDraw :=
  MemLp.of_bound measurable_score.aestronglyMeasurable 6 (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_pos (score_pos x)]; exact score_le x)

theorem finite_level (c : ℝ) : (score ⁻¹' {c} ∩ Ioo (0:ℝ) 1).Finite := by
  refine (show ({(8-c)/8, (c-4)/8, (11-c)/8, (c+1)/8} : Set ℝ).Finite by simp).subset ?_
  rintro x ⟨hx,h₀,h₁⟩
  change score x = c at hx
  have h : 1 < max (6 - |8*x-2|) (5 - |8*x-6|) := by
    rcases le_total x (1/2) with he|he
    · exact lt_max_of_lt_left (by rw [lt_sub_comm, abs_lt]; constructor <;> linarith)
    · exact lt_max_of_lt_right (by rw [lt_sub_comm, abs_lt]; constructor <;> linarith)
  rw [score, max_eq_right h.le, max_def] at hx
  simp only [mem_insert_iff, mem_singleton_iff]
  split at hx
  · rw [abs_eq_max_neg, max_def] at hx
    split at hx
    · exact Or.inr (Or.inr (Or.inr (by linarith)))
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
  · rw [abs_eq_max_neg, max_def] at hx
    split at hx
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inl (by linarith)

instance atomless : NullSingletonClass (unitDraw.map score) where
  measure_singleton c := by
    rw [Measure.map_apply measurable_score (measurableSet_singleton c), unitDraw,
      Measure.restrict_apply' measurableSet_Ioo]
    exact (finite_level c).measure_zero volume

theorem peak_values : score (1/4) = 6 ∧ score (1/2) = 4 ∧ score (3/4) = 5 := by
  norm_num [score, max_def]

theorem left_strict {x : ℝ} (hx : x ≠ 1/4) : score x < score (1/4) := by
  rw [peak_values.1, score]
  have h : 0 < |8*x-2| := abs_pos.mpr (by intro he; apply hx; linarith)
  exact max_lt (by norm_num) (max_lt (by linarith) (by linarith [abs_nonneg (8*x-6)]))

theorem right_strict {x : ℝ} (hx : 1/2 < x) (hne : x ≠ 3/4) :
    score x < score (3/4) := by
  rw [peak_values.2.2, score]
  have h : 0 < |8*x-6| := abs_pos.mpr (by intro he; apply hne; linarith)
  exact max_lt (by norm_num) (max_lt (by linarith [le_abs_self (8*x-2)]) (by linarith))

theorem cut_four :
    {x | 4 < score x} = Ioo 0 (1/2) ∪ Ioo (5/8) (7/8) := by
  ext x
  simp only [mem_ofPred_eq, score, lt_max_iff, lt_sub_comm (a := (4:ℝ)), abs_lt,
    mem_union, mem_Ioo]
  constructor
  · rintro (h|h|h)
    · norm_num at h
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  · rintro (h|h)
    · right; left; constructor <;> linarith
    · right; right; constructor <;> linarith

theorem cut_five : {x | 5 < score x} = Ioo (1/8) (3/8) := by
  ext x
  simp only [mem_ofPred_eq, score, lt_max_iff, lt_sub_comm (a := (5:ℝ)), abs_lt, mem_Ioo]
  constructor
  · rintro (h|h|h)
    · norm_num at h
    · constructor <;> linarith
    · linarith
  · intro h
    right; left; constructor <;> linarith

theorem disconnected_four : ¬ IsPreconnected {x | 4 < score x} := by
  rw [cut_four]
  intro h
  have hx : (1/4 : ℝ) ∈ Ioo 0 (1/2) ∪ Ioo (5/8) (7/8) := by norm_num
  have hz : (3/4 : ℝ) ∈ Ioo 0 (1/2) ∪ Ioo (5/8) (7/8) := by norm_num
  have := h.ordConnected.out hx hz (show (1/2 : ℝ) ∈ Icc (1/4) (3/4) by norm_num)
  norm_num at this

theorem connected_five : IsConnected {x | 5 < score x} := by
  rw [cut_five]
  exact ⟨⟨1/4, by norm_num⟩, isPreconnected_Ioo⟩

theorem above_four : RandomRank.above unitDraw score 4 = 3/4 := by
  have hd : Disjoint (Ioo (0:ℝ) (1/2)) (Ioo (5/8) (7/8)) := by
    refine disjoint_left.mpr fun x hx hz => ?_
    linarith [hx.2,hz.1]
  have hs : Ioo (0:ℝ) (1/2) ∪ Ioo (5/8) (7/8) ⊆ Ioo 0 1 := by
    rintro x (h|h) <;> constructor <;> linarith [h.1,h.2]
  rw [RandomRank.above, cut_four, unitDraw, measureReal_restrict_apply' measurableSet_Ioo,
    inter_eq_self_of_subset_left hs, measureReal_union hd measurableSet_Ioo
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top),
    Real.volume_real_Ioo, Real.volume_real_Ioo]
  norm_num

theorem above_five : RandomRank.above unitDraw score 5 = 1/4 := by
  have hs : Ioo (1/8:ℝ) (3/8) ⊆ Ioo 0 1 := Ioo_subset_Ioo (by norm_num) (by norm_num)
  rw [RandomRank.above, cut_five, unitDraw, measureReal_restrict_apply' measurableSet_Ioo,
    inter_eq_self_of_subset_left hs, Real.volume_real_Ioo]
  norm_num

/-- Indicator of the component containing the lower peak of the strict cut at score four. -/
def rightMark : ℝ → ℝ := (Ioo (5/8 : ℝ) (7/8)).indicator 1

theorem rightMark_measurable : Measurable rightMark :=
  measurable_const.indicator measurableSet_Ioo

theorem rightMark_bound (x : ℝ) : |rightMark x| ≤ 1 := by
  by_cases h : x ∈ Ioo (5/8 : ℝ) (7/8) <;> simp [rightMark, h]

theorem rightMark_moment {p : ℕ} (hp : 0 < p) :
    (∫ x, rightMark x ^ p ∂unitDraw) = 1/4 := by
  have he : (fun x => rightMark x ^ p) = rightMark := by
    ext x
    by_cases h : x ∈ Ioo (5/8 : ℝ) (7/8) <;> simp [rightMark, h, zero_pow hp.ne']
  have hs : Ioo (5/8:ℝ) (7/8) ⊆ Ioo 0 1 := Ioo_subset_Ioo (by norm_num) (by norm_num)
  rw [he, rightMark, integral_indicator_one measurableSet_Ioo, unitDraw,
    measureReal_restrict_apply' measurableSet_Ioo, inter_eq_self_of_subset_left hs,
    Real.volume_real_Ioo]
  norm_num

/-- The fixed-schedule report CLT uses only the original real coordinate. -/
theorem clt {t : ℕ} (ht : 0 < t) (K : Fin t → Kernel ℝ ℝ)
    (hK : ∀ i, IsMarkovKernel (K i)) (hrev : ∀ i, (K i).IsReversible unitDraw) :
    ∃ (S : RefreshSchedule (Plateau.witness t ht)) (P : Conull.Presentation S ℝ),
      P.Realizes unitDraw (RandomRank.scoreRank unitDraw score) K ∧ S.Reversible ∧ P.Laws K :=
  RandomRank.atomlessCLT unitDraw measurable_score ht K hK hrev

end ParticleReview.TwinPeaks
