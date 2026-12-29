module

public import ParticleAdaptivePair
import all ParticleAdaptiveWords

/-! # Determination of common-cut differences on the spectral grid

The strict operator radius leaves room for both net errors. At each
resolution the same rational mass approaching from below is used in
both terminal inflows, even on tied shells. This is the G4.14 argument
for variation of the walk with the mass held common.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NestedSampling
open scoped Topology
namespace ParticleReview.WalkFamily
variable {d m k : ℕ} {M : Model d} {P : Type} (W : WalkFamily M P) {ε : ℝ}

/-- Every sufficiently fine pair of representatives stays admissible. -/
theorem eventually_close_center {p q : P} (h : W.Close p q ε) :
    ∀ᶠ j in atTop, W.Close (W.center j p) (W.center j q) ε := by
  obtain ⟨b,hb,h⟩ := h
  let e (j : ℕ) := W.K * Real.sqrt (1 / ((j:ℝ)+1))
  have he : Tendsto e atTop (𝓝 0) := by
    simpa [e] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).sqrt.const_mul W.K
  have hs : Tendsto (fun j => b + e j + e j) atTop (𝓝 b) := by
    simpa only [add_zero] using (he.const_add b).add he
  filter_upwards [hs.eventually_lt_const hb] with j hj
  refine ⟨_,hj,fun a f hf hB x => ?_⟩
  have hp : |refreshProduct M (W.schedule (W.center j p)).moves a f x -
      refreshProduct M (W.schedule p).moves a f x| ≤ e j := by
    rw [abs_sub_comm]
    exact W.center_bound j p a hf hB x
  refine (abs_sub_le _ (refreshProduct M (W.schedule q).moves a f x) _).trans
    (add_le_add ?_ (W.center_bound j q a hf hB x))
  rw [add_comm]
  exact (abs_sub_le _ _ _).trans (add_le_add hp (h a f hf hB x))

private abbrev Node (r : ℕ) := Σ j : ℕ, Fin r → Fin (j+1)

private abbrev Grid (m k : ℕ) (ε : ℝ) :=
  WalkGridIndex W.rank m k × Icc (0:ℚ) 1 × {pq : Node W.rank × Node W.rank //
    W.Close (W.net pq.1.1 pq.1.2) (W.net pq.2.1 pq.2.2) ε}

private def readGrid (q : W.Grid m k ε) : W.PairIndex m k ε :=
  ⟨q.1.1,_,_,castWordMass q.2.1,q.2.2.property,(W.decode q.1).2.val,(W.decode q.1).2.property⟩

private def pairGrid (z : W.PairIndex m k ε) (j : ℕ)
    (h : W.Close (W.center j z.left) (W.center j z.right) ε) : W.Grid m k ε :=
  (⟨z.leaf,z.prefix.map (W.encodeLetter j),by simpa using z.hp⟩,
    rationalWordMass z.mass j,
    ⟨(⟨j,(W.approx j z.left).choose⟩,⟨j,(W.approx j z.right).choose⟩),h⟩)

/-- No exceptional points for any fixed word, including cells at 0 or 1. -/
theorem pairTest_determined {F : Fin m → Point d → ℝ} (hf : ∀ i, Measurable (F i))
    (hb : ∀ i x, |F i x| ≤ 1) (k : ℕ) (_hε : 0 < ε) :
    ∃ Q : Set (W.PairIndex m k ε), Q.Countable ∧ ∀ z : W.PairIndex m k ε, ∃ u : ℕ → Q, ∀ x,
      Tendsto (fun j => W.pairTest F (u j).val x) atTop (𝓝 (W.pairTest F z x)) := by
  refine ⟨range W.readGrid, countable_range _, fun z => ?_⟩
  obtain ⟨L,hL⟩ := eventually_atTop.mp (W.eventually_close_center z.near)
  let q (j : ℕ) := W.pairGrid z (j+L) (hL _ (Nat.le_add_left L j))
  refine ⟨fun j => ⟨W.readGrid (q j),mem_range_self _⟩,fun x => ?_⟩
  have ht (p : P) := W.tendsto_wordTest (hf z.leaf) (hb _)
    (z.prefix ++ [(p,.inflow z.mass)]) x
  have h := ((ht z.left).sub (ht z.right)).comp (tendsto_add_atTop_nat L)
  simp only [List.map_append,List.map_cons,List.map_nil] at h
  exact h

end ParticleReview.WalkFamily
