module

public import ParticleMeshGrid

/-! # Summation by parts on the powered-rank mesh

Each mesh cell runs from its left endpoint to its level. The first
cell starts at zero. A weighted sum of the values at the levels is the
sum of the cell increments weighted by the tail sums of the weights. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Real Topology NestedSampling
namespace ParticleReview.Shrinking
variable {p h : ℝ}

/-- Left endpoint of mesh cell `i`. The first cell starts at zero. -/
def meshLeft (p h : ℝ) (i : ℕ) : ℝ := if i = 0 then 0 else meshLevel p h (i-1)

/-- Tail sum of the weights from index `i` onward, including `i`. -/
def meshLambda {m : ℕ} (k : Fin m → ℕ) (i : Fin m) : ℝ :=
  ∑ j : Fin m, if i ≤ j then (k j:ℝ) else 0

theorem meshLambda_nonneg {m : ℕ} (k : Fin m → ℕ) (i : Fin m) : 0 ≤ meshLambda k i := by
  unfold meshLambda
  exact Finset.sum_nonneg fun j _ => by split_ifs <;> simp

private theorem level_nonneg (hh : 0 < h) (i : ℕ) : 0 ≤ meshLevel p h i :=
  rpow_nonneg (mul_nonneg (by positivity) hh.le) _

private theorem level_mono (hp : 0 < p) (hh : 0 < h) {i j : ℕ} (hij : i ≤ j) :
    meshLevel p h i ≤ meshLevel p h j := by
  unfold meshLevel
  have hc : (i:ℝ) ≤ j := by exact_mod_cast hij
  exact rpow_le_rpow (mul_nonneg (by positivity) hh.le)
    (mul_le_mul_of_nonneg_right (by linarith) hh.le) (inv_nonneg.mpr hp.le)

theorem meshLeft_nonneg (hp : 0 < p) (hh : 0 < h) (i : ℕ) : 0 ≤ meshLeft p h i := by
  unfold meshLeft
  split_ifs with hi
  · exact le_rfl
  · exact (level_nonneg hh 0).trans (level_mono hp hh (Nat.zero_le _))

theorem meshLeft_le (hp : 0 < p) (hh : 0 < h) (i : ℕ) :
    meshLeft p h i ≤ meshLevel p h i := by
  unfold meshLeft
  split_ifs with hi
  · exact level_nonneg hh i
  · exact level_mono hp hh (Nat.sub_le i 1)

theorem meshLevel_le_left (hp : 0 < p) (hh : 0 < h) {i j : ℕ} (hij : i < j) :
    meshLevel p h i ≤ meshLeft p h j := by
  unfold meshLeft
  have hj : ¬ j = 0 := by omega
  rw [ite_eq_right hj]
  exact level_mono hp hh (by omega)

/-- Summation by parts. The value at zero vanishes, so the increments
over cells `0, …, j` sum to the value at level `j`. -/
theorem mesh_telescope (p h : ℝ) {m : ℕ} (k : Fin m → ℕ) (Y : ℝ → ℝ) (hz : Y 0 = 0) :
    ∑ i : Fin m, meshLambda k i * (Y (meshLevel p h i.val) - Y (meshLeft p h i.val)) =
      ∑ j : Fin m, (k j : ℝ) * Y (meshLevel p h j.val) := by
  have hl : ∀ i : ℕ, meshLevel p h i = meshLeft p h (i+1) := fun i => by simp [meshLeft]
  have h0 : meshLeft p h 0 = 0 := by simp [meshLeft]
  have hs : ∀ n : ℕ, ∑ i ∈ Finset.range n,
      (Y (meshLevel p h i) - Y (meshLeft p h i)) = Y (meshLeft p h n) := by
    intro n
    simp_rw [hl]
    rw [Finset.sum_range_sub (fun i => Y (meshLeft p h i)) n, h0, hz, sub_zero]
  have hin : ∀ j : Fin m, ∑ i : Fin m,
      (if i ≤ j then (Y (meshLevel p h i.val) - Y (meshLeft p h i.val)) else 0) =
        Y (meshLevel p h j.val) := by
    intro j
    refine Eq.trans (Fin.sum_univ_eq_sum_range (fun i : ℕ =>
      if i ≤ j.val then (Y (meshLevel p h i) - Y (meshLeft p h i)) else 0) m) ?_
    have hf : (Finset.range m).filter (fun i => i ≤ j.val) = Finset.range (j.val+1) := by
      ext i
      have := j.isLt
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [← Finset.sum_filter, hf, hs, ← hl]
  simp only [meshLambda, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [← hin j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

end ParticleReview.Shrinking
