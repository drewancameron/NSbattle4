module

public import ParticleMenuStep

/-! # Which physical step sizes bridge the two peaks

The strict cut `{x | 4 < TwinPeaks.score x}` is `Ioo 0 (1/2) ∪ Ioo (5/8) (7/8)`.
The two intervals are its connected components and the gap between them has
length 1/8.

From every seed in `Ioo (1/8) (3/8)`, an open neighbourhood of the higher
peak at 1/4, one attempt of `intervalWalk (1/2)` proposes `x + 1/2` with
probability one half. This proposal lies in `Ioo (5/8) (7/8)` and its score
is exactly one below the score of the seed, so both ends of the move clear
the strict cut at four. The other half of the attempt proposes `x - 1/2`,
which leaves the unit interval. The kernel then returns the seed before
the separate strict rank test. The reverse move from every
seed in `Ioo (5/8) (7/8)`, an open neighbourhood of the lower peak at 3/4,
lands in `Ioo (1/8) (3/8)` with probability one half.

A walk whose step is at most 1/8 in absolute value, in particular
`intervalWalk (1/16)`, gives probability zero to the other component from
every seed of either component.

All probabilities concern one attempted move of the kernel itself. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
open scoped ENNReal Topology
namespace ParticleReview.Menu.Bridge
open TwinPeaks

/-! ## One attempt of the walk -/

theorem step_eq_or (h x : ℝ) : step h x = x + h ∨ step h x = x := by
  by_cases hm : x + h ∈ Ioo (0:ℝ) 1
  · exact Or.inl (step_of_mem hm)
  · exact Or.inr (step_of_notMem hm)

/-- One move never travels further than the step size. -/
theorem abs_step_sub_le (h x : ℝ) : |step h x - x| ≤ |h| := by
  rcases step_eq_or h x with e | e
  · rw [e, add_sub_cancel_left]
  · rw [e, sub_self, abs_zero]
    exact abs_nonneg h

theorem step_mem_Ioo {h x a b : ℝ} (ha : a < x - |h|) (hb : x + |h| < b) :
    step h x ∈ Ioo a b := by
  have hs := abs_le.mp (abs_step_sub_le h x)
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

theorem walk_eq_one {h x : ℝ} {B : Set ℝ} (hB : MeasurableSet B) (hp : step h x ∈ B)
    (hm : step (-h) x ∈ B) : intervalWalk h x B = 1 := by
  rw [intervalWalk_apply' h x hB, indicator_of_mem (show x ∈ step h ⁻¹' B from hp),
    indicator_of_mem (show x ∈ step (-h) ⁻¹' B from hm)]
  simpa using ENNReal.inv_two_add_inv_two

theorem walk_eq_zero {h x : ℝ} {B : Set ℝ} (hB : MeasurableSet B) (hp : step h x ∉ B)
    (hm : step (-h) x ∉ B) : intervalWalk h x B = 0 := by
  rw [intervalWalk_apply' h x hB, indicator_of_notMem (show x ∉ step h ⁻¹' B from hp),
    indicator_of_notMem (show x ∉ step (-h) ⁻¹' B from hm)]
  simp

/-- Exactly the `h` half of the attempt lands in `B`. -/
theorem walk_eq_half_plus {h x : ℝ} {B : Set ℝ} (hB : MeasurableSet B) (hp : step h x ∈ B)
    (hm : step (-h) x ∉ B) : intervalWalk h x B = 2⁻¹ := by
  rw [intervalWalk_apply' h x hB, indicator_of_mem (show x ∈ step h ⁻¹' B from hp),
    indicator_of_notMem (show x ∉ step (-h) ⁻¹' B from hm)]
  simp

/-- Exactly the `-h` half of the attempt lands in `B`. -/
theorem walk_eq_half_minus {h x : ℝ} {B : Set ℝ} (hB : MeasurableSet B) (hp : step h x ∉ B)
    (hm : step (-h) x ∈ B) : intervalWalk h x B = 2⁻¹ := by
  rw [intervalWalk_apply' h x hB, indicator_of_notMem (show x ∉ step h ⁻¹' B from hp),
    indicator_of_mem (show x ∈ step (-h) ⁻¹' B from hm)]
  simp

/-- A set further from the seed than the step size has probability zero. -/
theorem walk_gap {h x : ℝ} {B : Set ℝ} (hB : MeasurableSet B)
    (hg : ∀ y ∈ B, |h| < |y - x|) : intervalWalk h x B = 0 := by
  refine walk_eq_zero hB (fun hm => ?_) (fun hm => ?_)
  · exact absurd (hg _ hm) (not_lt.mpr (abs_step_sub_le h x))
  · exact absurd (hg _ hm) (not_lt.mpr ((abs_step_sub_le (-h) x).trans_eq (abs_neg h)))

/-! ## The two components of the strict cut at four -/

theorem measurableSet_cut (c : ℝ) : MeasurableSet {x | c < score x} :=
  measurableSet_lt measurable_const measurable_score

theorem high_subset_cut : Ioo (0:ℝ) (1/2) ⊆ {x | 4 < score x} := by
  rw [cut_four]
  exact subset_union_left

theorem low_subset_cut : Ioo (5/8:ℝ) (7/8) ⊆ {x | 4 < score x} := by
  rw [cut_four]
  exact subset_union_right

theorem core_subset_high : Ioo (1/8:ℝ) (3/8) ⊆ Ioo 0 (1/2) :=
  Ioo_subset_Ioo (by norm_num) (by norm_num)

theorem core_nhds : Ioo (1/8:ℝ) (3/8) ∈ 𝓝 (1/4:ℝ) :=
  Ioo_mem_nhds (by norm_num) (by norm_num)

theorem low_nhds : Ioo (5/8:ℝ) (7/8) ∈ 𝓝 (3/4:ℝ) :=
  Ioo_mem_nhds (by norm_num) (by norm_num)

/-- The component of the strict cut at four through any point near the higher peak. -/
theorem component_high {x : ℝ} (hx : x ∈ Ioo (0:ℝ) (1/2)) :
    connectedComponentIn {y | 4 < score y} x = Ioo 0 (1/2) := by
  have hc : connectedComponentIn {y | 4 < score y} x ⊆ Ioo 0 (1/2) ∪ Ioo (5/8) (7/8) :=
    (connectedComponentIn_subset _ _).trans cut_four.subset
  refine Subset.antisymm (fun y hy => ?_)
    (isPreconnected_Ioo.subset_connectedComponentIn hx high_subset_cut)
  rcases hc hy with h | h
  · exact h
  · exfalso
    have hm := hc (isPreconnected_connectedComponentIn.ordConnected.out
      (mem_connectedComponentIn (high_subset_cut hx)) hy
      (show (1/2:ℝ) ∈ Icc x y from ⟨hx.2.le, by linarith [h.1]⟩))
    norm_num at hm

/-- The component of the strict cut at four through any point near the lower peak. -/
theorem component_low {y : ℝ} (hy : y ∈ Ioo (5/8:ℝ) (7/8)) :
    connectedComponentIn {z | 4 < score z} y = Ioo (5/8) (7/8) := by
  have hc : connectedComponentIn {z | 4 < score z} y ⊆ Ioo 0 (1/2) ∪ Ioo (5/8) (7/8) :=
    (connectedComponentIn_subset _ _).trans cut_four.subset
  refine Subset.antisymm (fun z hz => ?_)
    (isPreconnected_Ioo.subset_connectedComponentIn hy low_subset_cut)
  rcases hc hz with h | h
  · exfalso
    have hm := hc (isPreconnected_connectedComponentIn.ordConnected.out hz
      (mem_connectedComponentIn (low_subset_cut hy))
      (show (1/2:ℝ) ∈ Icc z y from ⟨h.2.le, by linarith [hy.1]⟩))
    norm_num at hm
  · exact h

/-- Seen from the higher peak, the rest of the strict cut is the lower component. -/
theorem other_high {x : ℝ} (hx : x ∈ Ioo (0:ℝ) (1/2)) :
    {y | 4 < score y} \ connectedComponentIn {y | 4 < score y} x = Ioo (5/8) (7/8) := by
  rw [component_high hx, cut_four]
  ext y
  simp only [mem_sdiff, mem_union]
  constructor
  · rintro ⟨h | h, hn⟩
    · exact absurd h hn
    · exact h
  · exact fun h => ⟨Or.inr h, fun h' => by linarith [h'.2, h.1]⟩

/-- Seen from the lower peak, the rest of the strict cut is the higher component. -/
theorem other_low {y : ℝ} (hy : y ∈ Ioo (5/8:ℝ) (7/8)) :
    {z | 4 < score z} \ connectedComponentIn {z | 4 < score z} y = Ioo 0 (1/2) := by
  rw [component_low hy, cut_four]
  ext z
  simp only [mem_sdiff, mem_union]
  constructor
  · rintro ⟨h | h, hn⟩
    · exact h
    · exact absurd h hn
  · exact fun h => ⟨Or.inl h, fun h' => by linarith [h'.1, h.2]⟩

/-! ## Both ends of the long move clear the strict cut -/

/-- The move by one half from the higher peak costs exactly one unit of score. -/
theorem score_shift {x : ℝ} (hx : x ∈ Ioo (1/8:ℝ) (3/8)) :
    score (x + 1/2) = score x - 1 := by
  have ha : |8*x-2| < 1 := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h6 : 8*(x+1/2)-6 = 8*x-2 := by ring
  have h2 : (5:ℝ) - |8*x-6| ≤ 6 - |8*x-2| := by
    linarith [neg_le_abs (8*x-6), hx.2]
  have h3 : (6:ℝ) - |8*(x+1/2)-2| ≤ 5 - |8*x-2| := by
    linarith [le_abs_self (8*(x+1/2)-2), hx.1]
  rw [score, score, h6, max_eq_right h3, max_eq_left h2,
    max_eq_right (show (1:ℝ) ≤ 5 - |8*x-2| by linarith),
    max_eq_right (show (1:ℝ) ≤ 6 - |8*x-2| by linarith)]
  ring

theorem core_score {x : ℝ} (hx : x ∈ Ioo (1/8:ℝ) (3/8)) : 5 < score x := by
  have h : x ∈ {x | 5 < score x} := by rw [cut_five]; exact hx
  exact h

/-- The seed and the proposal `x + 1/2` both clear the strict cut at four. -/
theorem core_clear {x : ℝ} (hx : x ∈ Ioo (1/8:ℝ) (3/8)) :
    4 < score x ∧ 4 < score (x + 1/2) := by
  have h := core_score hx
  exact ⟨by linarith, by rw [score_shift hx]; linarith⟩

theorem low_sub_mem {y : ℝ} (hy : y ∈ Ioo (5/8:ℝ) (7/8)) : y - 1/2 ∈ Ioo (1/8:ℝ) (3/8) :=
  ⟨by linarith [hy.1], by linarith [hy.2]⟩

/-- The reverse move gains exactly one unit of score. -/
theorem score_shift_low {y : ℝ} (hy : y ∈ Ioo (5/8:ℝ) (7/8)) :
    score (y - 1/2) = score y + 1 := by
  have h := score_shift (low_sub_mem hy)
  rw [sub_add_cancel] at h
  linarith

/-- The seed and the proposal `y - 1/2` both clear the strict cut at four. The
proposal even clears the strict cut at five. -/
theorem low_clear {y : ℝ} (hy : y ∈ Ioo (5/8:ℝ) (7/8)) :
    4 < score y ∧ 5 < score (y - 1/2) :=
  ⟨low_subset_cut hy, core_score (low_sub_mem hy)⟩

/-! ## The step of one half bridges the gap in both directions -/

theorem step_half_core {x : ℝ} (hx : x ∈ Ioo (1/8:ℝ) (3/8)) :
    step (1/2) x = x + 1/2 ∧ step (-(1/2)) x = x :=
  ⟨step_of_mem ⟨by linarith [hx.1], by linarith [hx.2]⟩,
    step_of_notMem fun h => by linarith [h.1, hx.2]⟩

theorem step_half_low {y : ℝ} (hy : y ∈ Ioo (5/8:ℝ) (7/8)) :
    step (1/2) y = y ∧ step (-(1/2)) y = y - 1/2 :=
  ⟨step_of_notMem fun h => by linarith [h.2, hy.1], by
    rw [step_of_mem ⟨by linarith [hy.1], by linarith [hy.2]⟩, sub_eq_add_neg]⟩

/-- One attempt from near the higher peak lands in the lower component with
probability one half. -/
theorem half_core_low {x : ℝ} (hx : x ∈ Ioo (1/8:ℝ) (3/8)) :
    intervalWalk (1/2) x (Ioo (5/8) (7/8)) = 2⁻¹ := by
  obtain ⟨hp, hm⟩ := step_half_core hx
  refine walk_eq_half_plus measurableSet_Ioo ?_ ?_
  · rw [hp]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · rw [hm]
    exact fun h => by linarith [h.1, hx.2]

/-- The half blocked by the unit interval stays at the seed, so the whole attempt
remains in the strict cut at four. -/
theorem half_core_cut {x : ℝ} (hx : x ∈ Ioo (1/8:ℝ) (3/8)) :
    intervalWalk (1/2) x {y | 4 < score y} = 1 := by
  obtain ⟨hp, hm⟩ := step_half_core hx
  refine walk_eq_one (measurableSet_cut 4) ?_ ?_
  · rw [hp]
    exact (core_clear hx).2
  · rw [hm]
    exact (core_clear hx).1

/-- One attempt from the lower component lands near the higher peak with
probability one half. -/
theorem half_low_core {y : ℝ} (hy : y ∈ Ioo (5/8:ℝ) (7/8)) :
    intervalWalk (1/2) y (Ioo (1/8) (3/8)) = 2⁻¹ := by
  obtain ⟨hp, hm⟩ := step_half_low hy
  refine walk_eq_half_minus measurableSet_Ioo ?_ ?_
  · rw [hp]
    exact fun h => by linarith [h.2, hy.1]
  · rw [hm]
    exact low_sub_mem hy

/-- The same attempt gives the whole higher component probability one half. -/
theorem half_low_high {y : ℝ} (hy : y ∈ Ioo (5/8:ℝ) (7/8)) :
    intervalWalk (1/2) y (Ioo 0 (1/2)) = 2⁻¹ := by
  obtain ⟨hp, hm⟩ := step_half_low hy
  refine walk_eq_half_minus measurableSet_Ioo ?_ ?_
  · rw [hp]
    exact fun h => by linarith [h.2, hy.1]
  · rw [hm]
    exact core_subset_high (low_sub_mem hy)

theorem half_low_cut {y : ℝ} (hy : y ∈ Ioo (5/8:ℝ) (7/8)) :
    intervalWalk (1/2) y {z | 4 < score z} = 1 := by
  obtain ⟨hp, hm⟩ := step_half_low hy
  refine walk_eq_one (measurableSet_cut 4) ?_ ?_
  · rw [hp]
    exact (low_clear hy).1
  · rw [hm]
    exact high_subset_cut (core_subset_high (low_sub_mem hy))

/-! ## Steps of at most one eighth never bridge the gap -/

/-- From anywhere in the higher component a step of at most 1/8 gives the
lower component probability zero. -/
theorem short_high_low {h x : ℝ} (hh : |h| ≤ 1/8) (hx : x ∈ Ioo (0:ℝ) (1/2)) :
    intervalWalk h x (Ioo (5/8) (7/8)) = 0 :=
  walk_gap measurableSet_Ioo fun y hy =>
    lt_of_lt_of_le (by linarith [hy.1, hx.2]) (le_abs_self (y - x))

/-- From anywhere in the lower component a step of at most 1/8 gives the
higher component probability zero. -/
theorem short_low_high {h y : ℝ} (hh : |h| ≤ 1/8) (hy : y ∈ Ioo (5/8:ℝ) (7/8)) :
    intervalWalk h y (Ioo 0 (1/2)) = 0 :=
  walk_gap measurableSet_Ioo fun x hx =>
    lt_of_lt_of_le (by linarith [hy.1, hx.2]) (neg_le_abs (x - y))

/-- Near the higher peak a step of at most 1/8 stays in the higher component
with probability one. -/
theorem short_core_stay {h x : ℝ} (hh : |h| ≤ 1/8) (hx : x ∈ Ioo (1/8:ℝ) (3/8)) :
    intervalWalk h x (Ioo 0 (1/2)) = 1 :=
  walk_eq_one measurableSet_Ioo
    (step_mem_Ioo (by linarith [hx.1]) (by linarith [hx.2]))
    (step_mem_Ioo (by rw [abs_neg]; linarith [hx.1]) (by rw [abs_neg]; linarith [hx.2]))

theorem abs_sixteenth : |(1/16:ℝ)| ≤ 1/8 := abs_le.mpr ⟨by norm_num, by norm_num⟩

/-! ## Statements on the components of the strict cut -/

/-- From every seed in `Ioo (1/8) (3/8)` both ends of the move by one half clear
the strict cut at four. One attempt of `intervalWalk (1/2)` reaches the other
component of the cut with probability one half and stays in the cut with
probability one. One attempt of `intervalWalk (1/16)` reaches the other
component with probability zero and stays in the seed's component. -/
theorem from_high {x : ℝ} (hx : x ∈ Ioo (1/8:ℝ) (3/8)) :
    4 < score x ∧ 4 < score (x + 1/2) ∧
    intervalWalk (1/2) x
      ({y | 4 < score y} \ connectedComponentIn {y | 4 < score y} x) = 2⁻¹ ∧
    intervalWalk (1/2) x {y | 4 < score y} = 1 ∧
    intervalWalk (1/16) x
      ({y | 4 < score y} \ connectedComponentIn {y | 4 < score y} x) = 0 ∧
    intervalWalk (1/16) x (connectedComponentIn {y | 4 < score y} x) = 1 := by
  have hx' := core_subset_high hx
  rw [other_high hx', component_high hx']
  exact ⟨(core_clear hx).1, (core_clear hx).2, half_core_low hx, half_core_cut hx,
    short_high_low abs_sixteenth hx', short_core_stay abs_sixteenth hx⟩

/-- The reverse statement from every seed in `Ioo (5/8) (7/8)`. The small walk
may leave the strict cut from here, but it never reaches the other component. -/
theorem from_low {y : ℝ} (hy : y ∈ Ioo (5/8:ℝ) (7/8)) :
    4 < score y ∧ 4 < score (y - 1/2) ∧
    intervalWalk (1/2) y
      ({z | 4 < score z} \ connectedComponentIn {z | 4 < score z} y) = 2⁻¹ ∧
    intervalWalk (1/2) y {z | 4 < score z} = 1 ∧
    intervalWalk (1/16) y
      ({z | 4 < score z} \ connectedComponentIn {z | 4 < score z} y) = 0 := by
  rw [other_low hy]
  exact ⟨(low_clear hy).1, by linarith [(low_clear hy).2], half_low_high hy, half_low_cut hy,
    short_low_high abs_sixteenth hy⟩

/-- The comparison of the two step sizes holds on a whole neighbourhood of the
higher peak. -/
theorem eventually_high :
    ∀ᶠ x in 𝓝 (1/4:ℝ), 4 < score x ∧ 4 < score (x + 1/2) ∧
      intervalWalk (1/2) x
        ({y | 4 < score y} \ connectedComponentIn {y | 4 < score y} x) = 2⁻¹ ∧
      intervalWalk (1/2) x {y | 4 < score y} = 1 ∧
      intervalWalk (1/16) x
        ({y | 4 < score y} \ connectedComponentIn {y | 4 < score y} x) = 0 ∧
      intervalWalk (1/16) x (connectedComponentIn {y | 4 < score y} x) = 1 :=
  Filter.eventually_of_mem core_nhds fun _ hx => from_high hx

/-- The reverse comparison holds on a whole neighbourhood of the lower peak. -/
theorem eventually_low :
    ∀ᶠ y in 𝓝 (3/4:ℝ), 4 < score y ∧ 4 < score (y - 1/2) ∧
      intervalWalk (1/2) y
        ({z | 4 < score z} \ connectedComponentIn {z | 4 < score z} y) = 2⁻¹ ∧
      intervalWalk (1/2) y {z | 4 < score z} = 1 ∧
      intervalWalk (1/16) y
        ({z | 4 < score z} \ connectedComponentIn {z | 4 < score z} y) = 0 :=
  Filter.eventually_of_mem low_nhds fun _ hy => from_low hy

end ParticleReview.Menu.Bridge
