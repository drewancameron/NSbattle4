module

public import WordDifferenceClass

/-! # Countable determination for strictly close word pairs (G4.14) -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace NestedSampling
variable {d m k j : ℕ} {δ : ℝ}

private abbrev DifferenceGrid (m : ℕ) (S : Set (Icc (0:ℝ) 1)) :=
  Fin m × List (wordMassAlphabet S) × List (Bool × wordMassAlphabet S × wordMassAlphabet S)

private def gridBody {S : Set (Icc (0:ℝ) 1)} (g : DifferenceGrid m S) :=
  g.2.2.map fun b => (b.1, b.2.1.val, b.2.2.val)

private def gridPair {S : Set (Icc (0:ℝ) 1)} (g : DifferenceGrid m S) :
    WordDifferenceIndex m k j δ := by
  classical
  exact if h : g.2.1.length ≤ j ∧ g.2.2.length ≤ k ∧
      ∀ b ∈ gridBody g, |b.2.1.val-b.2.2.val| < δ then
    ⟨g.1, g.2.1.map Subtype.val, gridBody g, by simpa using h.1,
      by simpa [gridBody] using h.2.1, h.2.2⟩
  else ⟨g.1, [], [], Nat.zero_le _, Nat.zero_le _, by simp⟩

private def approxGrid (S : Set (Icc (0:ℝ) 1)) (z : WordDifferenceIndex m k j δ)
    (l : ℕ) : DifferenceGrid m S :=
  let f a := wordMassApproxWithFixed S a l
  (z.leaf, z.prefix.map f, z.body.map fun b => (b.1, f b.2.1, f b.2.2))

private theorem eventually_close_grid (S : Set (Icc (0:ℝ) 1)) (z : WordDifferenceIndex m k j δ) :
    ∀ᶠ l in atTop, ∀ b ∈ gridBody (approxGrid S z l), |b.2.1.val-b.2.2.val| < δ := by
  classical
  have h : ∀ᶠ l in atTop, ∀ b ∈ z.body.toFinset,
      |(wordMassApproxWithFixed S b.2.1 l).val.val - (wordMassApproxWithFixed S b.2.2 l).val.val| < δ := by
    apply (eventually_all_finset _).mpr
    intro b hb
    exact (((wordMassApproxWithFixed_from_below S b.2.1).2.sub
      (wordMassApproxWithFixed_from_below S b.2.2).2).abs).eventually_lt_const
        (z.close b (List.mem_toFinset.mp hb))
  filter_upwards [h] with l hl
  intro b hb
  simp only [gridBody, approxGrid, List.map_map, List.mem_map] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  exact hl a (List.mem_toFinset.mpr ha)

private theorem gridPair_eq (S : Set (Icc (0:ℝ) 1)) (z : WordDifferenceIndex m k j δ)
    (l : ℕ) (hl : ∀ b ∈ gridBody (approxGrid S z l), |b.2.1.val-b.2.2.val| < δ) :
    gridPair (k := k) (j := j) (δ := δ) (approxGrid S z l) =
      ⟨z.leaf, z.prefix.map (fun a => (wordMassApproxWithFixed S a l).val),
        gridBody (approxGrid S z l), by simpa using z.hp,
        by simpa [gridBody, approxGrid] using z.hk, hl⟩ := by
  have hg : (approxGrid S z l).2.1.length ≤ j ∧ (approxGrid S z l).2.2.length ≤ k ∧
      ∀ b ∈ gridBody (approxGrid S z l), |b.2.1.val-b.2.2.val| < δ := by
    simpa only [approxGrid, List.length_map] using And.intro z.hp (And.intro z.hk hl)
  rw [gridPair, dite_eq_left hg]
  simp [approxGrid, List.map_map, Function.comp_def]

private theorem approxGrid_test_tendsto (M : Model d) (F : Fin m → Point d → ℝ)
    (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1)
    (S : Set (Icc (0:ℝ) 1)) (z : WordDifferenceIndex m k j δ) (x : Point d) :
    Tendsto (fun l => wordDifferenceTest M F (gridPair (k := k) (j := j) (δ := δ) (approxGrid S z l)) x)
      atTop (𝓝 (wordDifferenceTest M F z x)) := by
  let w (l : ℕ) (a : List WordOp) :=
    (encodeWord (fun b => wordMassApproxWithFixed S b l) a).map (decodeWordOp Subtype.val)
  have hop (l : ℕ) (b : Bool) (a : Icc (0:ℝ) 1) :
      decodeWordOp Subtype.val (match wordLetter b a with
        | .cut x => Sum.inl (wordMassApproxWithFixed S x l)
        | .inflow x => Sum.inr (wordMassApproxWithFixed S x l)) =
      wordLetter b (wordMassApproxWithFixed S a l).val := by cases b <;> rfl
  have h (a : List WordOp) : Tendsto (fun l => wordTest M (F z.leaf) (w l a) x) atTop
      (𝓝 (wordTest M (F z.leaf) a x)) := tendsto_wordTest_withFixed M (hf _) (hb _) S a x
  apply ((h z.leftWord).sub (h z.rightWord)).congr'
  filter_upwards [eventually_close_grid S z] with l hl
  rw [gridPair_eq S z l hl]
  simp only [wordDifferenceTest, WordDifferenceIndex.leftWord, WordDifferenceIndex.rightWord,
    approxGrid, gridBody, w, encodeWord, List.map_append, List.map_map, Function.comp_def]
  congr 3 <;> apply List.map_congr_left <;> intro a ha
  all_goals exact hop l _ _

/-- Countable grid pairs in the original strict-radius class determine every
test pointwise. The same grid map is used for both words and their shared prefix.
Parameters in the specified countable set are held fixed at every resolution. -/
theorem wordDifferenceTest_countably_determined_withFixed (M : Model d) (F : Fin m → Point d → ℝ)
    (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1) (k j : ℕ) (δ : ℝ)
    (S : Set (Icc (0:ℝ) 1)) (hS : S.Countable) :
    ∃ Q : Set (WordDifferenceIndex m k j δ), Q.Countable ∧ ∀ z : WordDifferenceIndex m k j δ, ∃ (L : ℕ) (u : ℕ → Q),
      (∀ l, (u l).val.leaf = z.leaf ∧
        (u l).val.prefix = z.prefix.map (fun a => (wordMassApproxWithFixed S a (l+L)).val) ∧
        (u l).val.body = z.body.map (fun b => (b.1, (wordMassApproxWithFixed S b.2.1 (l+L)).val,
          (wordMassApproxWithFixed S b.2.2 (l+L)).val))) ∧
      ∀ x, Tendsto (fun l => wordDifferenceTest M F (u l).val x) atTop (𝓝 (wordDifferenceTest M F z x)) := by
  let : Countable (wordMassAlphabet S) := (countable_wordMassAlphabet hS).to_subtype
  let Q := range (gridPair (m := m) (k := k) (j := j) (δ := δ) (S := S))
  refine ⟨Q, countable_range _, fun z => ?_⟩
  obtain ⟨L,hL⟩ := eventually_atTop.mp (eventually_close_grid S z)
  refine ⟨L,fun l => ⟨_,mem_range_self (approxGrid S z (l+L))⟩, ?_, fun x =>
    (approxGrid_test_tendsto M F hf hb S z x).comp (tendsto_add_atTop_nat L)⟩
  intro l
  dsimp only
  rw [gridPair_eq S z (l+L) (hL _ (Nat.le_add_left L l))]
  simp [gridBody, approxGrid, List.map_map, Function.comp_def]

theorem wordDifferenceTest_countably_determined (M : Model d) (F : Fin m → Point d → ℝ)
    (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1) (k j : ℕ) (δ : ℝ) :
    ∃ Q : Set (WordDifferenceIndex m k j δ), Q.Countable ∧ ∀ i : WordDifferenceIndex m k j δ, ∃ u : ℕ → Q, ∀ x,
      Tendsto (fun l => wordDifferenceTest M F (u l).val x) atTop (𝓝 (wordDifferenceTest M F i x)) := by
  obtain ⟨Q,hQ,h⟩ := wordDifferenceTest_countably_determined_withFixed M F hf hb k j δ ∅ countable_empty
  refine ⟨Q,hQ,fun z => ?_⟩
  obtain ⟨_,u,_,hu⟩ := h z
  exact ⟨u,hu⟩

end NestedSampling
