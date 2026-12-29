module

public import Challenge

/-! # Normalizing separated points by cumulative travel

The supporting half-space at a point of positive separation contains
the origin as well as every later point. Its upper bound is therefore
nonnegative and remains valid when later points are divided by larger
radii. The aggregate estimate in the unit ball is a separate hypothesis.
-/

@[expose] public section
noncomputable section
open NestedSampling Finset
open scoped RealInnerProductSpace
namespace ParticleReview.Shrinking

variable {d m : ℕ}

/-- Separation from the origin and every later point, expressed by (9)
of the analytical proof. Indices with zero separation need no normal. -/
def TimeSeparation (m : ℕ) (x : ℕ → Point d) (u : ℕ → ℝ) : Prop :=
  ∀ i < m, 0 < u i → ∃ v : Point d, ‖v‖ ≤ 1 ∧ u i ≤ ⟪v,x i⟫ ∧
    ∀ j, i < j → j < m → ⟪v,x j⟫ ≤ ⟪v,x i⟫ - u i

/-- The unit ball estimate required for the prefix argument. Here the
supporting half-spaces need only contain later points. The parameter L
is the travel to separation ratio and Q bounds the total separation. -/
def TimeSeparationAggregate (d : ℕ) (L Q : ℝ) : Prop :=
  ∀ (m : ℕ) (x : ℕ → Point d) (u w : ℕ → ℝ),
    (∀ i < m, ‖x i‖ ≤ 1) →
    (∀ i < m, 0 ≤ u i ∧ u i ≤ 1) →
    (∀ i < m, 0 ≤ w i) →
    (∀ i, i+1 < m → ‖x (i+1) - x i‖ ≤ w i) →
    (∀ i < m, 0 < u i → ∃ v : Point d, ‖v‖ ≤ 1 ∧
      ∀ j, i < j → j < m → ⟪v,x j⟫ ≤ ⟪v,x i⟫ - u i) →
    (∑ i ∈ range m, w i) ≤ L * ∑ i ∈ range m, u i →
    (∑ i ∈ range m, u i) ≤ Q

private theorem separation_unit_step {x y : Point d} {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) (hab : b = a + t)
    (hy : ‖b⁻¹ • y‖ ≤ 1) (h : ‖y-x‖ ≤ t) :
    ‖b⁻¹ • y - a⁻¹ • x‖ ≤ 2 * (t/a) := by
  have heq : a • (b⁻¹ • y - a⁻¹ • x) = y - x - t • (b⁻¹ • y) := by
    rw [smul_sub,smul_inv_smul₀ ha.ne',← (show b - t = a by linarith only [hab])]
    rw [sub_smul,smul_inv_smul₀ hb.ne']
    abel
  rw [← mul_div_assoc,le_div_iff₀ ha,mul_comm _ a,← Real.norm_of_nonneg ha.le,
    ← norm_smul,Real.norm_of_nonneg ha.le,heq]
  refine (norm_sub_le ..).trans ?_
  rw [norm_smul,Real.norm_of_nonneg ht,two_mul]
  exact add_le_add h (mul_le_of_le_one_right ht hy)

variable {x : ℕ → Point d} {u w r : ℕ → ℝ}

/-- After normalization the requirements of the unit ball estimate
hold with twice the sum of the normalized travel allowances. -/
theorem time_separation_normalize {L Q : ℝ}
    (ha : TimeSeparationAggregate d L Q) (hs : TimeSeparation m x u)
    (hu : ∀ i < m, 0 ≤ u i) (hw : ∀ i < m, 0 ≤ w i)
    (hd : ∀ i, i+1 < m → ‖x (i+1) - x i‖ ≤ w i)
    (hx : ‖x 0‖ ≤ r 0) (hr : ∀ i ≤ m, 0 < r i)
    (hm : ∀ i j, i ≤ j → j ≤ m → r i ≤ r j)
    (hstep : ∀ i < m, r (i+1) = r i + w i)
    (ht : 2 * (∑ i ∈ range m, w i / r i) ≤ L * ∑ i ∈ range m, u i / r i) :
    (∑ i ∈ range m, u i / r i) ≤ Q := by
  have hxr (i : ℕ) (hi : i < m) : ‖x i‖ ≤ r i := by
    induction i with
    | zero => exact hx
    | succ i ih =>
      rw [hstep i (by omega),← sub_add_cancel (x (i+1)) (x i)]
      exact (norm_add_le ..).trans ((add_le_add (hd i hi) (ih (by omega))).trans_eq
        (add_comm ..))
  have hy (i : ℕ) (hi : i < m) : ‖(r i)⁻¹ • x i‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (hr i hi.le)).le,inv_mul_eq_div]
    exact (div_le_one (hr i hi.le)).mpr (hxr i hi)
  refine ha m (fun i => (r i)⁻¹ • x i) (fun i => u i / r i) (fun i => 2 * (w i / r i))
    hy ?_ ?_ ?_ ?_ ?_
  · intro i hi
    refine ⟨div_nonneg (hu i hi) (hr i hi.le).le,(div_le_one (hr i hi.le)).mpr ?_⟩
    by_cases hp : 0 < u i
    · obtain ⟨v,hv,huv,_⟩ := hs i hi hp
      exact huv.trans ((real_inner_le_norm ..).trans
        ((mul_le_of_le_one_left (norm_nonneg _) hv).trans (hxr i hi)))
    · exact (le_of_not_gt hp).trans (hr i hi.le).le
  · intro i hi
    exact mul_nonneg (by norm_num) (div_nonneg (hw i hi) (hr i hi.le).le)
  · intro i hi
    exact separation_unit_step (hr i (by omega)) (hr _ hi.le) (hw i (by omega))
      (hstep i (by omega)) (hy _ hi) (hd i hi)
  · intro i hi hp
    have hri := hr i hi.le
    have hup : 0 < u i := by simpa using (lt_div_iff₀ hri).mp hp
    obtain ⟨v,hv,huv,hv'⟩ := hs i hi hup
    refine ⟨v,hv,fun j hij hj => ?_⟩
    rw [real_inner_smul_right,real_inner_smul_right,inv_mul_eq_div,inv_mul_eq_div,← sub_div]
    exact (div_le_div_of_nonneg_right (hv' j hij hj) (hr j hj.le).le).trans
      (div_le_div_of_nonneg_left (sub_nonneg.mpr huv) hri (hm i j hij.le hj.le))
  · rw [← Finset.mul_sum]
    exact ht

end ParticleReview.Shrinking
