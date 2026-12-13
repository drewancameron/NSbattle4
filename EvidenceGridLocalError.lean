module

public import EvidenceGridCutStrip
public import EvidenceGridResidual
import EvidenceEmpiricalGridHorizon

/-! # One-cell comparison with the physical response integrand -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace NestedSampling
variable {d n : ℕ}

private theorem mask_error (P Q S : Prop) [Decidable P] [Decidable Q] [Decidable S]
    {U V D B : ℝ} (hD : 0 ≤ D) (hB : 0 ≤ B) (hU : |U| ≤ B)
    (hUV : Q → |U-V| ≤ D) (hS : ¬(P ↔ Q) → S) :
    |(if P then U else 0) - (if Q then V else 0)| ≤ D + (if S then B else 0) := by
  have hpos : 0 ≤ if S then B else 0 := by split <;> positivity
  by_cases hp : P <;> by_cases hq : Q
  · simpa [hp,hq] using (hUV hq).trans (le_add_of_nonneg_right hpos)
  · have hs := hS fun h => hq (h.mp hp)
    simp only [hp,hq,hs,ite_true,ite_false,sub_zero]
    linarith
  · have hs := hS fun h => hp (h.mpr hq)
    simp only [hp,hq,hs,ite_true,ite_false,zero_sub,abs_neg]
    have hv := abs_sub_le V U 0
    rw [sub_zero,sub_zero,abs_sub_comm V U] at hv
    linarith [hUV hq]
  · simp [hp,hq,add_nonneg hD hpos]

/-- Two deterministic terminal tests are compared with the empirical kernel
only when the true seed cut holds. A disagreement of the two seed cuts is
charged to the time strip for this same position. -/
theorem empiricalGridUpdate_error_le (M : Model d) (X : Label n → Point d)
    {η s H A eL eF : ℝ} (hs : 0 ≤ s) (hH : 0 ≤ H) (hA : 0 ≤ A)
    (heL : 0 ≤ eL) (heF : 0 ≤ eF) (x : Point d)
    (hfit : ∀ a ∈ Icc (0:ℝ) 1, |fittedMass M X a-a| ≤ η)
    (W : ℕ → Point d → ℝ) (F : Point d → ℝ)
    (hW : ∀ y, |W (completed n s+1) y| ≤ H)
    (hWF : ∀ y, |W (completed n s+1) y - F y| ≤ A)
    (hL : M.mass x < r s → |empiricalReplacementTest M X (r ((completed n s:ℝ)/population n)) M.likelihood x -
      replacementTest M (r s) M.likelihood x| ≤ eL)
    (hF : M.mass x < r s → |empiricalReplacementTest M X (r ((completed n s:ℝ)/population n)) F x -
      replacementTest M (r s) F x| ≤ eF) :
    |empiricalGridUpdate M X W (completed n s) x -
      (r s * evidenceForcing M s x + positiveGenerator M s F x)| ≤
        (2/population n+A+eL+eF) +
          (if |r s-M.mass x| ≤ η+1/population n then 2+H else 0) := by
  let j := completed n s
  let a := r ((j:ℝ)/population n)
  let P := empiricalReplacementTest M X a
  let Q := replacementTest M (r s)
  let U := a*(P M.likelihood x - M.likelihood x) + P (W (j+1)) x
  let V := r s*(Q M.likelihood x - M.likelihood x) + Q F x
  have hn : 0 < population n := by unfold population; positivity
  have ha : |a| ≤ 1 := by
    unfold a r; rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (Nat.cast_nonneg _) hn.le))
  have hr : |r s| ≤ 1 := by
    rw [r,abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (by linarith)
  have hlik (y) : |M.likelihood y| ≤ 1 := (abs_of_pos (M.likelihood_pos y)).trans_le (M.likelihood_le_one y)
  have hp : |P M.likelihood x-M.likelihood x| ≤ 2 :=
    (abs_sub ..).trans ((add_le_add (abs_empiricalReplacementTest_le M X a hlik x) (hlik x)).trans_eq (by norm_num))
  have hu : |U| ≤ 2+H := (abs_add_le ..).trans (add_le_add
    ((abs_mul ..).le.trans ((mul_le_mul ha hp (abs_nonneg _) zero_le_one).trans_eq (one_mul _)))
    (abs_empiricalReplacementTest_le M X a hW x))
  have hdiff (hq : M.mass x < r s) : |U-V| ≤ 2/population n+A+eL+eF := by
    have h1 : |(a-r s)*(P M.likelihood x-M.likelihood x)| ≤ 2/population n := by
      rw [abs_mul]
      exact (mul_le_mul (evidence_grid_mass_bounds n hs) hp (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have h2 : |r s*(P M.likelihood x-Q M.likelihood x)| ≤ eL := by
      rw [abs_mul]
      exact (mul_le_mul hr (hL hq) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h3 := abs_empiricalReplacementTest_sub_le M X a hWF x
    have heq : U-V = ((a-r s)*(P M.likelihood x-M.likelihood x) +
        r s*(P M.likelihood x-Q M.likelihood x)) +
        ((P (W (j+1)) x-P F x) + (P F x-Q F x)) := by unfold U V; ring
    rw [heq]
    refine (abs_add_le ..).trans ((add_le_add
      ((abs_add_le ..).trans (add_le_add h1 h2))
      ((abs_add_le ..).trans (add_le_add h3 (hF hq)))).trans_eq (by ring))
  have hm := mask_error (recordedPotentialCut (M.V ∘ X) a (M.V x)) (M.mass x < r s)
    (|r s-M.mass x| ≤ η+1/population n) (by positivity) (by positivity) hu hdiff
    (recordedGridCut_disagreement M n X hfit hs x)
  by_cases hP : recordedPotentialCut (M.V ∘ X) (r ((completed n s:ℝ)/population n)) (M.V x) <;>
    by_cases hQ : M.mass x < r s <;>
    simpa [empiricalGridUpdate, empiricalGridForcing, empiricalGridAction, evidenceForcing,
      positiveGenerator, cutTest, U, V, P, Q, a, j, hP, hQ] using hm

end NestedSampling
