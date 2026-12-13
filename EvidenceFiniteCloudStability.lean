module

public import EvidenceEmpiricalGridResponse

/-! # Stability from cumulative defects on a recorded set of points

For the empirical walk the only possible destinations are the current
seed and the original anchors. The bounds therefore need only hold on
a set containing the anchors and all seeds under consideration.
-/

@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace NestedSampling
variable {d n k : ℕ}

theorem abs_empiricalReplacementTest_le_on (M : Model d) (X : Label n → Point d)
    (a : ℝ) {S : Set (Point d)} (hX : ∀ i, X i ∈ S) {f : Point d → ℝ} {B : ℝ}
    (hb : ∀ x ∈ S, |f x| ≤ B) (x : Point d) (hx : x ∈ S) :
    |empiricalReplacementTest M X a f x| ≤ B := by
  have hi (m : ℕ) (y : Point d) (hy : y ∈ S) : |((empiricalAttemptTest M X a)^[m] f) y| ≤ B := by
    induction m generalizing y with
    | zero => exact hb y hy
    | succ m ih =>
      let g := (empiricalAttemptTest M X a)^[m] f
      let p := empiricalMoveProb M X a y
      have hp (i) : 0 ≤ p i := empiricalMoveProb_nonneg M X a y i
      have hr : 0 ≤ 1 - ∑ i, p i := sub_nonneg.mpr (sum_empiricalMoveProb_le_one M X a y)
      rw [Function.iterate_succ_apply']
      change |(∑ i, p i * g (X i)) + (1-∑ i, p i)*g y| ≤ B
      have hsum : |∑ i, p i * g (X i)| ≤ (∑ i, p i) * B := by
        rw [Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [abs_mul, abs_of_nonneg (hp i)]
        exact mul_le_mul_of_nonneg_left (ih _ (hX i)) (hp i)
      have hstay : |(1-∑ i, p i)*g y| ≤ (1-∑ i, p i)*B := by
        rw [abs_mul, abs_of_nonneg hr]
        exact mul_le_mul_of_nonneg_left (ih _ hy) hr
      exact (abs_add_le ..).trans ((add_le_add hsum hstay).trans_eq (by ring))
  exact hi M.T x hx

/-- The cut-and-walk letter at the left endpoint of cell l in the finite fit. -/
def empiricalGridAction (M : Model d) (X : Label n → Point d) (l : ℕ)
    (f : Point d → ℝ) (x : Point d) : ℝ :=
  let a := r ((l:ℝ) / population n)
  if recordedPotentialCut (M.V ∘ X) a (M.V x) then empiricalReplacementTest M X a f x else 0

theorem abs_empiricalGridAction_le_on (M : Model d) (X : Label n → Point d)
    (l : ℕ) {S : Set (Point d)} (hX : ∀ i, X i ∈ S) {f : Point d → ℝ} {B : ℝ}
    (hb : ∀ x ∈ S, |f x| ≤ B) (x : Point d) (hx : x ∈ S) :
    |empiricalGridAction M X l f x| ≤ B := by
  unfold empiricalGridAction
  dsimp only
  split
  · exact abs_empiricalReplacementTest_le_on M X _ hX hb x hx
  · simpa using (abs_nonneg _).trans (hb x hx)

/-- Discrete Gronwall with a signed cumulative defect. The estimate charges
the envelope of the accumulated error, allowing cancellation between cells. -/
theorem empiricalGridGronwall (M : Model d) (X : Label n → Point d)
    {S : Set (Point d)} (hX : ∀ i, X i ∈ S) {E β : ℕ → Point d → ℝ} {D : ℝ}
    (heq : ∀ j ≤ k, ∀ x ∈ S, E j x = β j x + (1/population n) *
      ∑ l ∈ Finset.Ico j k, empiricalGridAction M X l (E (l+1)) x)
    (hb : ∀ j ≤ k, ∀ x ∈ S, |β j x| ≤ D) :
    ∀ j ≤ k, ∀ x ∈ S, |E j x| ≤ D*(1+1/population n)^(k-j) := by
  let h := 1/population n
  have hh : 0 ≤ h := by unfold h population; positivity
  have hc (j : ℕ) (hj : j ≤ k) : ∀ x ∈ S,
      |E j x - β j x| ≤ D*((1+h)^(k-j)-1) := by
    induction hj using Nat.decreasingInduction with
    | self =>
      intro x hx
      simp [heq k le_rfl x hx]
    | of_succ j hj ih =>
      intro x hx
      have he (y) (hy : y ∈ S) : |E (j+1) y| ≤ D*(1+h)^(k-(j+1)) := by
        calc
          _ ≤ |E (j+1) y - β (j+1) y| + |β (j+1) y| :=
            by simpa only [sub_add_cancel] using abs_add_le (E (j+1) y - β (j+1) y) (β (j+1) y)
          _ ≤ _ := (add_le_add (ih y hy) (hb _ hj y hy)).trans_eq (by ring)
      have hstep : E j x - β j x = h * empiricalGridAction M X j (E (j+1)) x +
          (E (j+1) x - β (j+1) x) := by
        rw [heq j hj.le x hx, heq (j+1) hj x hx, Finset.sum_eq_sum_Ico_succ_bot hj]
        unfold h
        ring
      rw [hstep, show k-j = k-(j+1)+1 by omega, pow_succ]
      have ha := abs_empiricalGridAction_le_on M X j hX he x hx
      apply (abs_add_le ..).trans
      rw [abs_mul, abs_of_nonneg hh]
      exact (add_le_add (mul_le_mul_of_nonneg_left ha hh) (ih x hx)).trans_eq (by ring)
  intro j hj x hx
  have ht := abs_add_le (E j x - β j x) (β j x)
  rw [sub_add_cancel] at ht
  exact ht.trans ((add_le_add (hc j hj x hx) (hb j hj x hx)).trans_eq (by unfold h; ring))

end NestedSampling
