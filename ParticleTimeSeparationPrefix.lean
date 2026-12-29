module

public import ParticleTimeSeparationNormalize

/-! # Separation under a travel allowance on every prefix

From the aggregate estimate in the unit ball at ratio 2L+2, bound
both total travel and total separation. An initial allowance H is
available on every prefix and individual steps can have zero separation.
-/

@[expose] public section
noncomputable section
open NestedSampling Real Finset
namespace ParticleReview.Shrinking

variable {d m : ℕ} {x : ℕ → Point d} {u w r : ℕ → ℝ} {L H Q R : ℝ}

/-- Summation by parts. Keep the unused allowance at the new radius
in the induction, then drop its nonnegative contribution at the end. -/
private theorem separation_weighted_travel (hH : H ≤ r 0)
    (hr : ∀ i ≤ m, 0 < r i) (hm : ∀ i j, i ≤ j → j ≤ m → r i ≤ r j)
    (hp : ∀ j ≤ m, (∑ i ∈ range j, w i) ≤ H + L * ∑ i ∈ range j, u i) :
    (∑ i ∈ range m, w i / r i) ≤ 1 + L * ∑ i ∈ range m, u i / r i := by
  let A (k : ℕ) := H + L * (∑ i ∈ range k, u i) - ∑ i ∈ range k, w i
  have hA (k : ℕ) (hk : k ≤ m) : 0 ≤ A k := sub_nonneg.mpr (hp k hk)
  have h (k : ℕ) (hk : k ≤ m) :
      (∑ i ∈ range k, w i / r i) + A k / r k ≤ 1 + L * ∑ i ∈ range k, u i / r i := by
    induction k with
    | zero => simpa [A] using (div_le_one (hr 0 hk)).mpr hH
    | succ k ih =>
      have hk' := Nat.le_of_succ_le hk
      have hstep := div_le_div_of_nonneg_left (hA _ hk) (hr _ hk')
        (hm k (k+1) (by omega) hk)
      refine (add_le_add le_rfl hstep).trans ?_
      rw [sum_range_succ,sum_range_succ,
        show A (k+1) = A k + L * u k - w k by unfold A; rw [sum_range_succ,sum_range_succ]; ring,
        sub_div,add_div,mul_div_assoc]
      linarith only [ih hk']
  exact (le_add_of_nonneg_right (div_nonneg (hA m le_rfl)
    (hr m le_rfl).le)).trans (h m le_rfl)

/-- Exponentiating the normalized travel bound, equation (10). -/
private theorem separation_radius (hr : ∀ i ≤ m, 0 < r i)
    (hstep : ∀ i < m, r (i+1) = r i + w i) :
    r m ≤ r 0 * exp (∑ i ∈ range m, w i / r i) := by
  suffices ∀ k ≤ m, r k ≤ r 0 * exp (∑ i ∈ range k, w i / r i) from this m le_rfl
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' := Nat.le_of_succ_le hk
    rw [sum_range_succ,Real.exp_add,← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (ih hk') (exp_pos _).le)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (hr k hk').le)
    rw [mul_add,mul_div_cancel₀ _ (hr k hk').ne',mul_one,add_comm (w k) (r k),hstep k hk]

/-- Equation (11) with an explicit hypothesis for the unit ball
estimate. The radius need only dominate the starting norm and slack. -/
theorem time_separation_prefix_bounds
    (hL : 1 ≤ L) (hQ : 1 ≤ Q) (ha : TimeSeparationAggregate d (2*L+2) Q)
    (hs : TimeSeparation m x u) (hu : ∀ i < m, 0 ≤ u i) (hw : ∀ i < m, 0 ≤ w i)
    (hd : ∀ i, i+1 < m → ‖x (i+1) - x i‖ ≤ w i)
    (hp : ∀ j ≤ m, (∑ i ∈ range j, w i) ≤ H + L * ∑ i ∈ range j, u i)
    (hR : 0 < R) (hx : ‖x 0‖ ≤ R) (hH : H ≤ R) :
    R + (∑ i ∈ range m, w i) ≤ R * exp ((L+1)*Q) ∧
      (∑ i ∈ range m, u i) ≤ R * Q * exp ((L+1)*Q) := by
  let r (k : ℕ) := R + ∑ i ∈ range k, w i
  have hzero : r 0 = R := by simp [r]
  have hm (i j : ℕ) (hij : i ≤ j) (hj : j ≤ m) : r i ≤ r j :=
    add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (range_mono hij)
      (fun a ha _ => hw a ((mem_range.mp ha).trans_le hj)))
  have hr (i : ℕ) (hi : i ≤ m) : 0 < r i := hR.trans_le
    (hzero.ge.trans (hm 0 i (Nat.zero_le _) hi))
  have hstep (i : ℕ) (_ : i < m) : r (i+1) = r i + w i := by
    unfold r
    rw [sum_range_succ,add_assoc]
  have hW := separation_weighted_travel (hH.trans hzero.ge) hr hm hp
  have hU : (∑ i ∈ range m, u i / r i) ≤ Q := by
    rcases le_total (∑ i ∈ range m, u i / r i) 1 with h|h
    · exact h.trans hQ
    exact time_separation_normalize ha hs hu hw hd (hx.trans hzero.ge) hr hm hstep
      (by linarith only [hW,h])
  have hT : r m ≤ R * exp ((L+1)*Q) := by
    refine (separation_radius hr hstep).trans ?_
    rw [hzero]
    apply mul_le_mul_of_nonneg_left _ hR.le
    apply exp_le_exp.mpr
    exact hW.trans (by linarith only [hQ,mul_le_mul_of_nonneg_left hU (zero_le_one.trans hL)])
  refine ⟨hT,?_⟩
  calc
    (∑ i ∈ range m, u i) ≤ ∑ i ∈ range m, r m * (u i / r i) := by
      apply sum_le_sum
      intro i hi
      have h := mem_range.mp hi
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (hm i m h.le le_rfl)
        (div_nonneg (hu i h) (hr i h.le).le))
      rw [mul_div_cancel₀ _ (hr i h.le).ne']
    _ = r m * (∑ i ∈ range m, u i / r i) := (mul_sum ..).symm
    _ ≤ r m * Q := mul_le_mul_of_nonneg_left hU (hr m le_rfl).le
    _ ≤ R * exp ((L+1)*Q) * Q := mul_le_mul_of_nonneg_right hT (zero_le_one.trans hQ)
    _ = R * Q * exp ((L+1)*Q) := by ring

/-- Choose the initial radius 1+H+‖x 0‖ to bound the sum of the
separations by a single exponential times the starting scale. -/
theorem time_separation_prefix
    (hL : 1 ≤ L) (hH : 0 ≤ H) (hQ : 1 ≤ Q)
    (ha : TimeSeparationAggregate d (2*L+2) Q)
    (hs : TimeSeparation m x u) (hu : ∀ i < m, 0 ≤ u i) (hw : ∀ i < m, 0 ≤ w i)
    (hd : ∀ i, i+1 < m → ‖x (i+1) - x i‖ ≤ w i)
    (hp : ∀ j ≤ m, (∑ i ∈ range j, w i) ≤ H + L * ∑ i ∈ range j, u i) :
    (∑ i ∈ range m, u i) ≤ (1+H+‖x 0‖) * exp ((L+2)*Q) := by
  have hR : 0 < 1+H+‖x 0‖ := by positivity
  refine (time_separation_prefix_bounds hL hQ ha hs hu hw hd hp hR
    (by linarith only [hH]) (by linarith only [norm_nonneg (x 0)])).2.trans ?_
  rw [mul_assoc,show (L+2)*Q = Q+(L+1)*Q by ring,Real.exp_add]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp Q)) (exp_pos _).le) hR.le

end ParticleReview.Shrinking
