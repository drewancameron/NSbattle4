module

public import ParticleTwinPeaks
public import ParticleAdaptiveEncode
public import ParticlePayoff

/-! # Strict cuts and fluid crossings through a change of components

Level three contains the full prior and corresponds to time zero. The
connected cut at 13/4 still contains both peaks but gives a positive time.
At four the peaks are separated, and at five only the higher peak survives. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling Real
namespace ParticleReview

namespace PositivePayoff
variable {d : ℕ} (g : PositivePayoff d) (M : Model d)

theorem remainder_pos {t : ℝ} (ht : 0 ≤ t) : 0 < g.remainder M t := by
  have hp : 0 < t+1 := by positivity
  have hn : 0 ≤ g.remainder M (t+1) := by
    rw [g.remainder_eq]
    exact integral_nonneg (fun x => (g.pos x).le)
  exact hn.trans_lt (g.remainder_strictAnti M ht hp.le (lt_add_one t))

/-- Choose a fixed positive tolerance at any interior mass. -/
theorem crossing_at_mass {a : ℝ} (ha : 0 < a) (hb : a < 1) :
    ∃ δ : ℝ, 0 < δ ∧ 0 < -log a ∧ g.gapCentre M δ (-log a) = 0 := by
  have ht := neg_pos.mpr (Real.log_neg ha hb)
  have hr := g.remainder_pos M ht.le
  have hl : g.remainder M (-log a) < g.mean M := by
    rw [← g.remainder_zero M]
    exact g.remainder_strictAnti M le_rfl ht.le ht
  have hd := sub_pos.mpr hl
  refine ⟨g.remainder M (-log a) / (g.mean M - g.remainder M (-log a)),
    div_pos hr hd, ht, ?_⟩
  rw [gapCentre]
  field_simp
  ring

end PositivePayoff

namespace TwinPeaks

private theorem cut_connected_range {c : ℝ} (hc : 1 < c) (hu : c < 7/2) :
    {x | c < score x} = Ioo ((c-4)/8) ((11-c)/8) := by
  ext x
  simp only [mem_ofPred_eq, score, lt_max_iff, lt_sub_comm (a := c), abs_lt, mem_Ioo]
  constructor
  · rintro (h|h|h)
    · exact False.elim ((not_lt.mpr hc.le) h)
    · constructor <;> linarith
    · constructor <;> linarith
  · intro h
    right
    rcases le_total x (9/16) with hx|hx
    · left; constructor <;> linarith
    · right; constructor <;> linarith

theorem cut_three : {x | 3 < score x} = Ioo (-1/8) 1 := by
  rw [cut_connected_range (by norm_num) (by norm_num)]
  norm_num

theorem cut_low : {x | 13/4 < score x} = Ioo (-3/32) (31/32) := by
  rw [cut_connected_range (by norm_num) (by norm_num)]
  norm_num

theorem connected_three : IsConnected {x | 3 < score x} := by
  rw [cut_three]
  exact ⟨⟨1/4, by norm_num⟩, isPreconnected_Ioo⟩

theorem connected_low : IsConnected {x | 13/4 < score x} := by
  rw [cut_low]
  exact ⟨⟨1/4, by norm_num⟩, isPreconnected_Ioo⟩

theorem above_three : RandomRank.above unitDraw score 3 = 1 := by
  rw [RandomRank.above, cut_three, unitDraw, measureReal_restrict_apply' measurableSet_Ioo,
    inter_eq_self_of_subset_right (Ioo_subset_Ioo (by norm_num) le_rfl), Real.volume_real_Ioo]
  norm_num

theorem above_low : RandomRank.above unitDraw score (13/4) = 31/32 := by
  rw [RandomRank.above, cut_low, unitDraw, measureReal_restrict_apply' measurableSet_Ioo,
    Ioo_inter_Ioo, Real.volume_real_Ioo]
  norm_num

/-- The two displayed intervals exhaust the strict cut and are precisely
the connected components containing the left and right peaks. -/
theorem components_four :
    connectedComponentIn {x | 4 < score x} (1/4) = Ioo 0 (1/2) ∧
    connectedComponentIn {x | 4 < score x} (3/4) = Ioo (5/8) (7/8) := by
  rw [cut_four]
  let D : Set ℝ := Ioo 0 (1/2) ∪ Ioo (5/8) (7/8)
  have hgap : (1/2:ℝ) ∉ D := by norm_num [D]
  have hl : (1/4:ℝ) ∈ D := by norm_num [D]
  have hr : (3/4:ℝ) ∈ D := by norm_num [D]
  constructor
  · refine Subset.antisymm ?_ (isPreconnected_Ioo.subset_connectedComponentIn
      (by norm_num) subset_union_left)
    intro x hx
    rcases connectedComponentIn_subset D _ hx with h|h
    · exact h
    · exact False.elim (hgap (connectedComponentIn_subset D _ <|
        isPreconnected_connectedComponentIn.ordConnected.out (mem_connectedComponentIn hl) hx
          ⟨by norm_num, by linarith [h.1]⟩))
  · refine Subset.antisymm ?_ (isPreconnected_Ioo.subset_connectedComponentIn
      (by norm_num) subset_union_right)
    intro x hx
    rcases connectedComponentIn_subset D _ hx with h|h
    · exact False.elim (hgap (connectedComponentIn_subset D _ <|
        isPreconnected_connectedComponentIn.ordConnected.out hx (mem_connectedComponentIn hr)
          ⟨h.2.le, by norm_num⟩))
    · exact h

variable {M : Model 2} {encode : Point 2 → ℝ} {G : Set (Point 2)}
  (h : Conull.ScoreEncoding M unitDraw score encode G)

def payoff : PositivePayoff 2 where
  value := score ∘ encode
  measurable := measurable_score.comp h.measurable_encode
  pos x := score_pos (encode x)
  bound := 6
  bounded x := by rw [Function.comp_apply, abs_of_pos (score_pos _)]; exact score_le _

theorem crossing_low :
    ∃ δ : ℝ, 0 < δ ∧ 0 < -log (31/32) ∧ (payoff h).gapCentre M δ (-log (31/32)) = 0 :=
  (payoff h).crossing_at_mass M (by norm_num) (by norm_num)

theorem crossing_four :
    ∃ δ : ℝ, 0 < δ ∧ 0 < -log (3/4) ∧ (payoff h).gapCentre M δ (-log (3/4)) = 0 :=
  (payoff h).crossing_at_mass M (by norm_num) (by norm_num)

theorem crossing_five :
    ∃ δ : ℝ, 0 < δ ∧ 0 < -log (1/4) ∧ (payoff h).gapCentre M δ (-log (1/4)) = 0 :=
  (payoff h).crossing_at_mass M (by norm_num) (by norm_num)

theorem gap_three (δ : ℝ) :
    0 < (payoff h).gapCentre M δ (-log (RandomRank.above unitDraw score 3)) := by
  rw [above_three, Real.log_one, neg_zero, PositivePayoff.gapCentre,
    (payoff h).remainder_zero]
  have hp := (payoff h).remainder_pos M (le_refl 0)
  rw [(payoff h).remainder_zero] at hp
  linarith

include h in
/-- At the nominal mass of a score cut the physical and target strict
events agree almost everywhere, including at the component changes. -/
theorem ae_cut {c a : ℝ} (ha : RandomRank.above unitDraw score c = a) :
    ∀ᵐ x ∂M.prior, M.mass x < a ↔ c < score (encode x) := by
  have hn : ∀ᵐ x ∂M.prior, M.mass x ≠ a := by
    simp only [ae_iff, not_not]
    change M.prior (M.mass ⁻¹' {a}) = 0
    rw [← Measure.map_apply M.measurable_mass (measurableSet_singleton a), M.map_mass]
    exact measure_singleton _
  filter_upwards [hn, h.ae_rank] with x hx hr
  rw [← hr, ← ha] at hx ⊢
  exact ⟨fun he => lt_of_not_ge fun hn => he.not_ge (RandomRank.above_antitone _ _ hn),
    fun he => lt_of_le_of_ne (RandomRank.above_antitone _ _ he.le) hx⟩

end TwinPeaks
end ParticleReview
