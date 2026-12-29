module

public import ParticleGrowingMesh
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Choosing sparse rows for a fixed Borel mark

At stage i prescribe the mark on a small set of ranks. The next row
is chosen after the previous population is known. Its exceptional set
has a geometric measure bound divided by the previous square root.
Thus all later changes together are negligible even at the fluctuation
scale of row i. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter Topology NestedSampling
namespace ParticleReview.Growing.Wide

private theorem geometric_union {μ : Measure ℝ} [IsFiniteMeasure μ] (E : ℕ → Set ℝ)
    {a : ℝ} (ha : 0 ≤ a) (h : ∀ i, μ.real (E i) ≤ a / 2 / 2^i) :
    μ.real (⋃ i, E i) ≤ a := by
  apply ENNReal.toReal_le_of_le_ofReal ha
  refine (measure_iUnion_le E).trans ?_
  have hs := hasSum_geometric_two' a
  have he : (∑' i : ℕ, ENNReal.ofReal (a / 2 / 2^i)) = ENNReal.ofReal a := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) hs.summable, hs.tsum_eq]
  refine le_trans ?_ he.le
  exact ENNReal.tsum_le_tsum fun i => by
    simpa using ENNReal.ofReal_le_ofReal (h i)

/-- Given arbitrarily late rows satisfying a condition P and with small
sets at each stage, choose rows so the total measure is small and future
sets have negligible measure at the current square-root scale. -/
theorem sparse_rows {μ : Measure ℝ} [IsFiniteMeasure μ] (E : ℕ → ℕ → Set ℝ) (P : ℕ → ℕ → Prop)
    (hE : ∀ i, ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, μ.real (E i n) ≤ ε ∧ P i n)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ i, P i (φ i)) ∧
      μ.real (⋃ i, E i (φ i)) ≤ δ ∧
      ∀ i, sqrt (population (φ i)) * μ.real (⋃ l : ℕ, E (i+1+l) (φ (i+1+l))) ≤
        δ / 2^(i+1) := by
  let R n := sqrt (population n)
  have hR n : 0 < R n := by unfold R population; positivity
  have hR' n : 1 ≤ R n := by
    unfold R
    apply Real.one_le_sqrt.mpr
    unfold population
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hstep (i m : ℕ) : ∃ n : ℕ, m < n ∧ μ.real (E i n) ≤ δ / 2 / 2^i / R m ∧ P i n :=
    frequently_atTop'.mp (hE i _ (by have := hR m; positivity)) m
  choose next hnext using hstep
  let φ : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (next 0 0) (fun i m => next (i+1) m)
  have hm : StrictMono φ := strictMono_nat_of_lt_succ fun i => (hnext (i+1) (φ i)).1
  have hrow (i) : μ.real (E i (φ i)) ≤ δ / 2 / 2^i ∧ P i (φ i) := by
    have h i m : μ.real (E i (next i m)) ≤ δ / 2 / 2^i ∧ P i (next i m) :=
      ⟨(hnext i m).2.1.trans (div_le_self (by positivity) (hR' m)), (hnext i m).2.2⟩
    cases i with
    | zero => exact h 0 0
    | succ i => exact h (i+1) (φ i)
  refine ⟨φ,hm,fun i => (hrow i).2,geometric_union _ hδ.le (fun i => (hrow i).1),?_⟩
  intro i
  change R (φ i) * _ ≤ _
  apply (le_div_iff₀' (hR (φ i))).mp
  apply geometric_union _ (by have := hR (φ i); positivity)
  intro l
  rw [show i+1+l = i+l+1 by omega]
  refine (hnext (i+l+1) (φ (i+l))).2.1.trans ?_
  have hle : R (φ i) ≤ R (φ (i+l)) := by
    unfold R population
    exact sqrt_le_sqrt (add_le_add_left (Nat.cast_le.mpr (hm.monotone (Nat.le_add_right i l))) _)
  refine (div_le_div_of_nonneg_left (by positivity) (hR (φ i)) hle).trans_eq ?_
  rw [show i+l+1 = i+1+l by omega, pow_add]
  ring

/-- A rank is marked when some prescription marks it and no later
prescription touches it. This also defines the value on ranks lying
in infinitely many of the sets. -/
def marked (E A : ℕ → Set ℝ) :=
  ⋃ i, A i \ ⋃ l : ℕ, E (i+1+l)

theorem measurableSet_marked (E A : ℕ → Set ℝ)
    (hE : ∀ i, MeasurableSet (E i)) (hA : ∀ i, MeasurableSet (A i)) :
    MeasurableSet (marked E A) :=
  MeasurableSet.iUnion fun i => (hA i).diff (MeasurableSet.iUnion fun _ => hE _)

theorem marked_subset {E A : ℕ → Set ℝ} (h : ∀ i, A i ⊆ E i) : marked E A ⊆ ⋃ i, E i :=
  iUnion_mono fun i => sdiff_subset.trans (h i)

theorem mem_marked_iff {E A : ℕ → Set ℝ} (h : ∀ i, A i ⊆ E i)
    {i : ℕ} {x : ℝ} (hx : x ∈ E i) (ht : x ∉ ⋃ l : ℕ, E (i+1+l)) :
    x ∈ marked E A ↔ x ∈ A i := by
  constructor
  · intro hm
    obtain ⟨j,hj,hn⟩ := mem_iUnion.mp hm
    rcases lt_trichotomy j i with hji|rfl|hij
    · obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hji
      exact (hn (mem_iUnion.mpr ⟨l,hl ▸ hx⟩)).elim
    · exact hj
    · obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hij
      exact (ht (mem_iUnion.mpr ⟨l,hl ▸ h j hj⟩)).elim
  · exact fun hi => mem_iUnion.mpr ⟨i,hi,ht⟩

end ParticleReview.Growing.Wide
