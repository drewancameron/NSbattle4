module

public import RefreshDifferenceClass
public import RefreshApproximation
import all WordDifferenceDetermination

/-! # G4.14 for close pairs of scheduled words

Use the common countable grid of parameter pairs. Approximating every
free coordinate from below also handles atoms at an attempted destination.
The strict radius keeps all sufficiently fine approximants admissible. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace NestedSampling.RefreshSchedule
variable {d m k j : ℕ} {M : Model d} (S : RefreshSchedule M) {δ : ℝ}

private theorem approxGrid_test_tendsto (F : Fin m → Point d → ℝ)
    (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1)
    (A : Set (Icc (0:ℝ) 1)) (z : WordDifferenceIndex m k j δ) (x : Point d) :
    Tendsto (fun l => S.wordDifferenceTest F (gridPair (k := k) (j := j) (δ := δ) (approxGrid A z l)) x)
      atTop (𝓝 (S.wordDifferenceTest F z x)) := by
  let w (l : ℕ) (a : List WordOp) :=
    (encodeWord (fun b => wordMassApproxWithFixed A b l) a).map (decodeWordOp Subtype.val)
  have hop (l : ℕ) (b : Bool) (a : Icc (0:ℝ) 1) :
      decodeWordOp Subtype.val (match wordLetter b a with
        | .cut x => Sum.inl (wordMassApproxWithFixed A x l)
        | .inflow x => Sum.inr (wordMassApproxWithFixed A x l)) =
      wordLetter b (wordMassApproxWithFixed A a l).val := by cases b <;> rfl
  have h (a : List WordOp) : Tendsto (fun l => refreshWordTest M S.moves (F z.leaf) (w l a) x) atTop
      (𝓝 (refreshWordTest M S.moves (F z.leaf) a x)) := S.tendsto_refreshWordTest_withFixed (hf _) (hb _) A a x
  apply ((h z.leftWord).sub (h z.rightWord)).congr'
  filter_upwards [eventually_close_grid A z] with l hl
  rw [gridPair_eq A z l hl]
  simp only [wordDifferenceTest, WordDifferenceIndex.leftWord, WordDifferenceIndex.rightWord,
    approxGrid, gridBody, w, encodeWord, List.map_append, List.map_map, Function.comp_def]
  congr 3 <;> apply List.map_congr_left <;> intro a ha
  all_goals exact hop l _ _

/-- Countable grid pairs in the original strict-radius class determine every
test pointwise. The same grid map is used for both words and their shared prefix.
Parameters in the specified countable set are held fixed at every resolution. -/
theorem wordDifferenceTest_countably_determined_withFixed (F : Fin m → Point d → ℝ)
    (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1) (k j : ℕ) (δ : ℝ)
    (A : Set (Icc (0:ℝ) 1)) (hA : A.Countable) :
    ∃ Q : Set (WordDifferenceIndex m k j δ), Q.Countable ∧ ∀ z : WordDifferenceIndex m k j δ, ∃ (L : ℕ) (u : ℕ → Q),
      (∀ l, (u l).val.leaf = z.leaf ∧
        (u l).val.prefix = z.prefix.map (fun a => (wordMassApproxWithFixed A a (l+L)).val) ∧
        (u l).val.body = z.body.map (fun b => (b.1, (wordMassApproxWithFixed A b.2.1 (l+L)).val,
          (wordMassApproxWithFixed A b.2.2 (l+L)).val))) ∧
      ∀ x, Tendsto (fun l => S.wordDifferenceTest F (u l).val x) atTop (𝓝 (S.wordDifferenceTest F z x)) := by
  let : Countable (wordMassAlphabet A) := (countable_wordMassAlphabet hA).to_subtype
  let Q := range (gridPair (m := m) (k := k) (j := j) (δ := δ) (S := A))
  refine ⟨Q, countable_range _, fun z => ?_⟩
  obtain ⟨L,hL⟩ := eventually_atTop.mp (eventually_close_grid A z)
  refine ⟨L,fun l => ⟨_,mem_range_self (approxGrid A z (l+L))⟩, ?_, fun x =>
    (S.approxGrid_test_tendsto F hf hb A z x).comp (tendsto_add_atTop_nat L)⟩
  intro l
  dsimp only
  rw [gridPair_eq A z (l+L) (hL _ (Nat.le_add_left L l))]
  simp [gridBody, approxGrid, List.map_map, Function.comp_def]

theorem wordDifferenceTest_countably_determined (F : Fin m → Point d → ℝ)
    (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1) (k j : ℕ) (δ : ℝ) :
    ∃ Q : Set (WordDifferenceIndex m k j δ), Q.Countable ∧ ∀ i : WordDifferenceIndex m k j δ, ∃ u : ℕ → Q, ∀ x,
      Tendsto (fun l => S.wordDifferenceTest F (u l).val x) atTop (𝓝 (S.wordDifferenceTest F i x)) := by
  obtain ⟨Q,hQ,h⟩ := S.wordDifferenceTest_countably_determined_withFixed F hf hb k j δ ∅ countable_empty
  refine ⟨Q,hQ,fun z => ?_⟩
  obtain ⟨_,u,_,hu⟩ := h z
  exact ⟨u,hu⟩

end NestedSampling.RefreshSchedule
