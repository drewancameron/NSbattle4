module

public import ParticleTwinPeaksCuts

/-! # The exact saddle between the two triangular peaks

The two peaks meet at `x = 9/16`, where the score equals `7/2`. This is the
strict minimum of the score between the peaks. For every level `c ≥ 1` the
strict cut is the union of one open interval around each peak. Below `7/2`
the two intervals overlap and the cut is a single interval. From `7/2` up to
five they are disjoint, and at `7/2` exactly their closures share only the
saddle point. From five the lower peak has disappeared. The masses are
piecewise linear in the level, and every level strictly between three and six
has a positive fluid crossing time for the same encoding. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling Real
namespace ParticleReview.TwinPeaks

/-! ## The saddle point -/

theorem score_saddle : score (9/16) = 7/2 := by
  norm_num [score, max_def]

/-- Between the two peaks the score exceeds its saddle value away from `9/16`. -/
theorem saddle_lt {x : ℝ} (hx : x ∈ Icc (1/4 : ℝ) (3/4)) (hne : x ≠ 9/16) :
    7/2 < score x := by
  rw [score]
  rcases lt_or_gt_of_ne hne with h|h
  · exact lt_max_of_lt_right (lt_max_of_lt_left (by
      rw [lt_sub_comm, abs_lt]; constructor <;> linarith [hx.1, hx.2]))
  · exact lt_max_of_lt_right (lt_max_of_lt_right (by
      rw [lt_sub_comm, abs_lt]; constructor <;> linarith [hx.1, hx.2]))

theorem saddle_le {x : ℝ} (hx : x ∈ Icc (1/4 : ℝ) (3/4)) : 7/2 ≤ score x := by
  by_cases hne : x = 9/16
  · rw [hne, score_saddle]
  · exact (saddle_lt hx hne).le

/-- The saddle minimises the score on the segment joining the two peaks. -/
theorem saddle_isMinOn : IsMinOn score (Icc (1/4 : ℝ) (3/4)) (9/16) :=
  isMinOn_iff.mpr fun x hx => by rw [score_saddle]; exact saddle_le hx

/-! ## Strict cuts at every level -/

/-- One open interval around each peak. The intervals may overlap or be empty. -/
theorem cut_union {c : ℝ} (hc : 1 ≤ c) :
    {x | c < score x} = Ioo ((c-4)/8) ((8-c)/8) ∪ Ioo ((c+1)/8) ((11-c)/8) := by
  ext x
  simp only [mem_ofPred_eq, score, lt_max_iff, lt_sub_comm (a := c), abs_lt, mem_union,
    mem_Ioo]
  constructor
  · rintro (h|h|h)
    · exact False.elim (not_lt.mpr hc h)
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  · rintro (h|h)
    · right; left; constructor <;> linarith
    · right; right; constructor <;> linarith

/-- Strictly below the saddle the two intervals overlap. -/
theorem cut_joined {c : ℝ} (hc : 1 ≤ c) (hu : c < 7/2) :
    {x | c < score x} = Ioo ((c-4)/8) ((11-c)/8) := by
  rw [cut_union hc]
  ext x
  simp only [mem_union, mem_Ioo]
  constructor
  · rintro (h|h) <;> constructor <;> linarith [h.1, h.2]
  · intro h
    rcases le_total x (9/16) with hx|hx
    · left; constructor <;> linarith [h.1, h.2]
    · right; constructor <;> linarith [h.1, h.2]

/-- From the saddle upward the two intervals are disjoint. -/
theorem disjoint_split {c : ℝ} (hc : 7/2 ≤ c) :
    Disjoint (Ioo ((c-4)/8) ((8-c)/8)) (Ioo ((c+1)/8) ((11-c)/8)) :=
  disjoint_left.mpr fun x hx hz => by linarith [hx.2, hz.1]

/-- The critical cut: two open intervals meeting only at the excluded saddle. -/
theorem cut_saddle :
    {x | 7/2 < score x} = Ioo (-1/16) (9/16) ∪ Ioo (9/16) (15/16) := by
  rw [cut_union (by norm_num)]
  norm_num

/-- From level five only the interval around the higher peak remains. -/
theorem cut_single {c : ℝ} (hc : 5 ≤ c) :
    {x | c < score x} = Ioo ((c-4)/8) ((8-c)/8) := by
  rw [cut_union (by linarith), Ioo_eq_empty (a := (c+1)/8) (not_lt.mpr (by linarith)),
    union_empty]

theorem cut_high : {x | 21/4 < score x} = Ioo (5/32) (11/32) := by
  rw [cut_single (by norm_num)]
  norm_num

/-! ## Connectedness and components -/

theorem connected_below {c : ℝ} (hu : c < 7/2) : IsConnected {x | c < score x} := by
  rcases lt_or_ge c 1 with hc|hc
  · have he : {x | c < score x} = univ :=
      eq_univ_of_forall fun x => hc.trans_le (le_max_left _ _)
    rw [he]
    exact isConnected_univ
  · rw [cut_joined hc hu]
    exact ⟨⟨1/4, by constructor <;> linarith⟩, isPreconnected_Ioo⟩

theorem disconnected_split {c : ℝ} (hc : 7/2 ≤ c) (hu : c < 5) :
    ¬ IsPreconnected {x | c < score x} := by
  intro h
  have hl : (1/4 : ℝ) ∈ {x | c < score x} := by
    change c < score (1/4)
    rw [peak_values.1]
    linarith
  have hr : (3/4 : ℝ) ∈ {x | c < score x} := by
    change c < score (3/4)
    rw [peak_values.2.2]
    exact hu
  have hm : (9/16 : ℝ) ∈ {x | c < score x} :=
    h.ordConnected.out hl hr (show (9/16 : ℝ) ∈ Icc (1/4) (3/4) by norm_num)
  change c < score (9/16) at hm
  rw [score_saddle] at hm
  linarith

theorem connected_single {c : ℝ} (hc : 5 ≤ c) (hu : c < 6) :
    IsConnected {x | c < score x} := by
  rw [cut_single hc]
  exact ⟨⟨1/4, by constructor <;> linarith⟩, isPreconnected_Ioo⟩

theorem disconnected_saddle : ¬ IsPreconnected {x | 7/2 < score x} :=
  disconnected_split le_rfl (by norm_num)

theorem connected_high : IsConnected {x | 21/4 < score x} :=
  connected_single (by norm_num) (by norm_num)

/-- The two peaks lie in one component of the strict cut exactly below the
saddle value. -/
theorem peaks_joined_iff {c : ℝ} (hc : c < 5) :
    3/4 ∈ connectedComponentIn {x | c < score x} (1/4) ↔ c < 7/2 := by
  have hl : (1/4 : ℝ) ∈ {x | c < score x} := by
    change c < score (1/4)
    rw [peak_values.1]
    linarith
  constructor
  · intro h
    have hm : (9/16 : ℝ) ∈ {x | c < score x} :=
      connectedComponentIn_subset _ _
        (isPreconnected_connectedComponentIn.ordConnected.out (mem_connectedComponentIn hl) h
          (show (9/16 : ℝ) ∈ Icc (1/4) (3/4) by norm_num))
    change c < score (9/16) at hm
    rwa [score_saddle] at hm
  · intro h
    have hs : Icc (1/4 : ℝ) (3/4) ⊆ {x | c < score x} := fun x hx => h.trans_le (saddle_le hx)
    exact isPreconnected_Icc.subset_connectedComponentIn
      (show (1/4 : ℝ) ∈ Icc (1/4 : ℝ) (3/4) by norm_num) hs
      (show (3/4 : ℝ) ∈ Icc (1/4 : ℝ) (3/4) by norm_num)

/-- From the saddle up to five the two intervals are precisely the connected
components containing the higher and the lower peak. -/
theorem components_split {c : ℝ} (hc : 7/2 ≤ c) (hu : c < 5) :
    connectedComponentIn {x | c < score x} (1/4) = Ioo ((c-4)/8) ((8-c)/8) ∧
    connectedComponentIn {x | c < score x} (3/4) = Ioo ((c+1)/8) ((11-c)/8) := by
  rw [cut_union (by linarith)]
  have hgap : (8-c)/8 ∉ Ioo ((c-4)/8) ((8-c)/8) ∪ Ioo ((c+1)/8) ((11-c)/8) := by
    rintro (h|h)
    · exact lt_irrefl _ h.2
    · linarith [h.1]
  have hl : (1/4 : ℝ) ∈ Ioo ((c-4)/8) ((8-c)/8) ∪ Ioo ((c+1)/8) ((11-c)/8) :=
    Or.inl ⟨by linarith, by linarith⟩
  have hr : (3/4 : ℝ) ∈ Ioo ((c-4)/8) ((8-c)/8) ∪ Ioo ((c+1)/8) ((11-c)/8) :=
    Or.inr ⟨by linarith, by linarith⟩
  constructor
  · refine Subset.antisymm ?_ (isPreconnected_Ioo.subset_connectedComponentIn
      ⟨by linarith, by linarith⟩ subset_union_left)
    intro x hx
    rcases connectedComponentIn_subset _ _ hx with h|h
    · exact h
    · exact False.elim (hgap (connectedComponentIn_subset _ _ <|
        isPreconnected_connectedComponentIn.ordConnected.out (mem_connectedComponentIn hl) hx
          ⟨by linarith, by linarith [h.1]⟩))
  · refine Subset.antisymm ?_ (isPreconnected_Ioo.subset_connectedComponentIn
      ⟨by linarith, by linarith⟩ subset_union_right)
    intro x hx
    rcases connectedComponentIn_subset _ _ hx with h|h
    · exact False.elim (hgap (connectedComponentIn_subset _ _ <|
        isPreconnected_connectedComponentIn.ordConnected.out hx (mem_connectedComponentIn hr)
          ⟨h.2.le, by linarith⟩))
    · exact h

theorem components_saddle :
    connectedComponentIn {x | 7/2 < score x} (1/4) = Ioo (-1/16) (9/16) ∧
    connectedComponentIn {x | 7/2 < score x} (3/4) = Ioo (9/16) (15/16) := by
  have h := components_split (c := 7/2) le_rfl (by norm_num)
  norm_num at h
  rw [neg_div]
  exact h

/-- At the critical level the closures of the two components share exactly
the saddle point. -/
theorem closure_saddle :
    closure (Ioo (-1/16 : ℝ) (9/16)) ∩ closure (Ioo (9/16 : ℝ) (15/16)) = {9/16} := by
  rw [closure_Ioo (by norm_num), closure_Ioo (by norm_num)]
  ext x
  simp only [mem_inter_iff, mem_Icc, mem_singleton_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact le_antisymm h₁.2 h₂.1
  · rintro rfl
    norm_num

/-- Strictly above the saddle the two intervals have disjoint closures. -/
theorem closure_split {c : ℝ} (hc : 7/2 < c) :
    Disjoint (closure (Ioo ((c-4)/8) ((8-c)/8))) (closure (Ioo ((c+1)/8) ((11-c)/8))) := by
  refine Disjoint.mono (closure_minimal Ioo_subset_Icc_self isClosed_Icc)
    (closure_minimal Ioo_subset_Icc_self isClosed_Icc) (disjoint_left.mpr fun x hx hz => ?_)
  linarith [hx.2, hz.1]

/-! ## Prior mass of the strict cuts -/

theorem mass_inside {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    unitDraw.real (Ioo a b) = b - a := by
  rw [unitDraw, measureReal_restrict_apply' measurableSet_Ioo,
    inter_eq_self_of_subset_left (Ioo_subset_Ioo ha hb), Real.volume_real_Ioo_of_le hab]

theorem mass_clipped {a b : ℝ} (ha : a ≤ 0) (h0 : 0 ≤ b) (hb : b ≤ 1) :
    unitDraw.real (Ioo a b) = b := by
  have he : Ioo a b ∩ Ioo 0 1 = Ioo 0 b := by
    ext x
    simp only [mem_inter_iff, mem_Ioo]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨h₂.1, h₁.2⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨⟨ha.trans_lt h₁, h₂⟩, h₁, h₂.trans_le hb⟩
  rw [unitDraw, measureReal_restrict_apply' measurableSet_Ioo, he,
    Real.volume_real_Ioo_of_le h0, sub_zero]

theorem above_joined {c : ℝ} (hc : 3 ≤ c) (hu : c < 7/2) :
    RandomRank.above unitDraw score c = (11-c)/8 := by
  rw [RandomRank.above, cut_joined (by linarith) hu,
    mass_clipped (by linarith) (by linarith) (by linarith)]

theorem above_split_low {c : ℝ} (hc : 7/2 ≤ c) (hu : c ≤ 4) :
    RandomRank.above unitDraw score c = (18-3*c)/8 := by
  rw [RandomRank.above, cut_union (by linarith),
    measureReal_union (disjoint_split hc) measurableSet_Ioo (measure_ne_top _ _)
      (measure_ne_top _ _),
    mass_clipped (by linarith) (by linarith) (by linarith),
    mass_inside (by linarith) (by linarith) (by linarith)]
  ring

theorem above_split_high {c : ℝ} (hc : 4 ≤ c) (hu : c ≤ 5) :
    RandomRank.above unitDraw score c = (11-2*c)/4 := by
  rw [RandomRank.above, cut_union (by linarith),
    measureReal_union (disjoint_split (by linarith)) measurableSet_Ioo (measure_ne_top _ _)
      (measure_ne_top _ _),
    mass_inside (by linarith) (by linarith) (by linarith),
    mass_inside (by linarith) (by linarith) (by linarith)]
  ring

theorem above_single {c : ℝ} (hc : 5 ≤ c) (hu : c ≤ 6) :
    RandomRank.above unitDraw score c = (6-c)/4 := by
  rw [RandomRank.above, cut_single hc, mass_inside (by linarith) (by linarith) (by linarith)]
  ring

theorem above_saddle : RandomRank.above unitDraw score (7/2) = 15/16 := by
  rw [above_split_low le_rfl (by norm_num)]
  norm_num

theorem above_high : RandomRank.above unitDraw score (21/4) = 3/16 := by
  rw [above_single (by norm_num) (by norm_num)]
  norm_num

theorem above_mem_Ioo {c : ℝ} (hc : 3 < c) (hu : c < 6) :
    RandomRank.above unitDraw score c ∈ Ioo (0 : ℝ) 1 := by
  rcases lt_or_ge c (7/2) with h₁|h₁
  · rw [above_joined hc.le h₁]
    constructor <;> linarith
  rcases le_total c 4 with h₂|h₂
  · rw [above_split_low h₁ h₂]
    constructor <;> linarith
  rcases le_total c 5 with h₃|h₃
  · rw [above_split_high h₂ h₃]
    constructor <;> linarith
  · rw [above_single h₃ hu.le]
    constructor <;> linarith

/-! ## Fluid crossings for the same encoding -/

variable {M : Model 2} {encode : Point 2 → ℝ} {G : Set (Point 2)}
  (h : Conull.ScoreEncoding M unitDraw score encode G)

theorem crossing_saddle :
    ∃ δ : ℝ, 0 < δ ∧ 0 < -log (15/16) ∧ (payoff h).gapCentre M δ (-log (15/16)) = 0 :=
  (payoff h).crossing_at_mass M (by norm_num) (by norm_num)

theorem crossing_high :
    ∃ δ : ℝ, 0 < δ ∧ 0 < -log (3/16) ∧ (payoff h).gapCentre M δ (-log (3/16)) = 0 :=
  (payoff h).crossing_at_mass M (by norm_num) (by norm_num)

/-- Every level strictly between three and six has a positive crossing time
at its own strict mass, on both sides of each change of components. -/
theorem crossing_level {c : ℝ} (hc : 3 < c) (hu : c < 6) :
    ∃ δ : ℝ, 0 < δ ∧ 0 < -log (RandomRank.above unitDraw score c) ∧
      (payoff h).gapCentre M δ (-log (RandomRank.above unitDraw score c)) = 0 :=
  (payoff h).crossing_at_mass M (above_mem_Ioo hc hu).1 (above_mem_Ioo hc hu).2

include h in
theorem ae_saddle : ∀ᵐ x ∂M.prior, M.mass x < 15/16 ↔ 7/2 < score (encode x) :=
  ae_cut h above_saddle

include h in
theorem ae_high : ∀ᵐ x ∂M.prior, M.mass x < 3/16 ↔ 21/4 < score (encode x) :=
  ae_cut h above_high

end ParticleReview.TwinPeaks
