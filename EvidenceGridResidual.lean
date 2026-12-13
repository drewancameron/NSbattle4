module

public import EvidenceFiniteCloudStability

/-! # The cumulative defect of a target in the empirical grid recursion -/

@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace NestedSampling
variable {d n k : ℕ}

/-- The fitted likelihood change, including the mass factor and strict cut. -/
def empiricalGridForcing (M : Model d) (X : Label n → Point d) (j : ℕ) (x : Point d) : ℝ :=
  let a := r ((j:ℝ)/population n)
  if recordedPotentialCut (M.V ∘ X) a (M.V x) then
    a * (empiricalReplacementTest M X a M.likelihood x - M.likelihood x)
  else 0

/-- The grid evaluates the continuation at the next index and the cut at j. -/
def empiricalGridUpdate (M : Model d) (X : Label n → Point d)
    (W : ℕ → Point d → ℝ) (j : ℕ) (x : Point d) : ℝ :=
  empiricalGridForcing M X j x + empiricalGridAction M X j (W (j+1)) x

/-- Signed cumulative residual, retaining the target's terminal value. -/
def gridCorrectionDefect (M : Model d) (X : Label n → Point d) (k : ℕ)
    (W : ℕ → Point d → ℝ) (j : ℕ) (x : Point d) : ℝ :=
  (1 / population n) * (∑ l ∈ Finset.Ico j k, empiricalGridUpdate M X W l x) - W j x

@[simp] theorem gridCorrectionDefect_terminal (M : Model d) (X : Label n → Point d)
    (k : ℕ) (W : ℕ → Point d → ℝ) (x : Point d) :
    gridCorrectionDefect M X k W k x = -W k x := by simp [gridCorrectionDefect]

theorem empiricalReplacementTest_sub (M : Model d) (X : Label n → Point d) (a : ℝ)
    (f g : Point d → ℝ) (x : Point d) :
    empiricalReplacementTest M X a (fun y => f y - g y) x =
      empiricalReplacementTest M X a f x - empiricalReplacementTest M X a g x := by
  have he (m : ℕ) : (empiricalAttemptTest M X a)^[m] (fun y => f y - g y) =
      fun y => ((empiricalAttemptTest M X a)^[m] f) y - ((empiricalAttemptTest M X a)^[m] g) y := by
    induction m with
    | zero => rfl
    | succ m ih =>
      funext y
      simp only [Function.iterate_succ_apply', ih, empiricalAttemptTest, mul_sub,
        Finset.sum_sub_distrib]
      ring
  exact congrFun (he M.T) x

theorem empiricalGridUpdate_sub (M : Model d) (X : Label n → Point d)
    (V W : ℕ → Point d → ℝ) (j : ℕ) (x : Point d) :
    empiricalGridUpdate M X V j x - empiricalGridUpdate M X W j x =
      empiricalGridAction M X j (fun y => V (j+1) y - W (j+1) y) x := by
  simp only [empiricalGridUpdate, add_sub_add_left_eq_sub, empiricalGridAction]
  split <;> simp [empiricalReplacementTest_sub]

/-- Exact telescoping up to the last complete cell, including an empty interval. -/
theorem empiricalGridCorrection_eq_sum (M : Model d) (X : Label n → Point d)
    {j : ℕ} (hj : j ≤ k) (x : Point d) :
    empiricalGridCorrection M X (k-j) j x = (1/population n) *
      ∑ l ∈ Finset.Ico j k, empiricalGridUpdate M X
        (fun i => empiricalGridCorrection M X (k-i) i) l x := by
  induction hj using Nat.decreasingInduction with
  | self => simp [empiricalGridCorrection]
  | of_succ j hj ih =>
    rw [Finset.sum_eq_sum_Ico_succ_bot hj, mul_add, ← ih]
    rw [empiricalGridCorrection_step M X hj x]
    simp only [empiricalGridUpdate, empiricalGridForcing, empiricalGridAction]
    split <;> ring

/-- A single envelope for the signed cumulative defects suffices. Both the
target and the set of points may depend on the same original cloud. -/
theorem empiricalGridCorrection_sub_le_of_defect (M : Model d) (X : Label n → Point d)
    {S : Set (Point d)} (hX : ∀ i, X i ∈ S) {W : ℕ → Point d → ℝ} {D : ℝ}
    (hb : ∀ j ≤ k, ∀ x ∈ S, |gridCorrectionDefect M X k W j x| ≤ D) :
    ∀ j ≤ k, ∀ x ∈ S, |empiricalGridCorrection M X (k-j) j x - W j x| ≤
      D * Real.exp ((k:ℝ)/population n) := by
  let V := fun j => empiricalGridCorrection M X (k-j) j
  let E := fun j x => V j x - W j x
  have heq (j) (hj : j ≤ k) (x) (_hx : x ∈ S) :
      E j x = gridCorrectionDefect M X k W j x + (1/population n) *
        ∑ l ∈ Finset.Ico j k, empiricalGridAction M X l (E (l+1)) x := by
    have hv : V j x = (1/population n) *
        ∑ l ∈ Finset.Ico j k, empiricalGridUpdate M X V l x :=
      empiricalGridCorrection_eq_sum M X hj x
    have he (l) : empiricalGridAction M X l (E (l+1)) x =
        empiricalGridUpdate M X V l x - empiricalGridUpdate M X W l x :=
      (empiricalGridUpdate_sub M X V W l x).symm
    change V j x - W j x = _
    simp only [hv, gridCorrectionDefect, he, Finset.sum_sub_distrib]
    ring
  intro j hj x hx
  have hD := (abs_nonneg _).trans (hb j hj x hx)
  have hN : 0 < population n := by unfold population; positivity
  refine (empiricalGridGronwall M X hX heq hb j hj x hx).trans ?_
  apply mul_le_mul_of_nonneg_left _ hD
  calc
    _ ≤ Real.exp (1 / population n) ^ (k-j) := pow_le_pow_left₀ (by positivity)
      (by simpa only [add_comm] using Real.add_one_le_exp (1 / population n)) _
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, mul_one_div]
      exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (by exact_mod_cast Nat.sub_le k j) hN.le)

end NestedSampling
