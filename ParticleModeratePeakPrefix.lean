module

public import ParticleModeratePeakStep
public import ParticleModeratePeakAssembly

/-! # Inner-cut totals on the complete fixed prefix

Solving the discrete majorant recursion costs at most exp(2l) on the
prefix of length l. The event does not depend on the choice of mark.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling Real
namespace ParticleReview.Shrinking.Peak
variable {d : ℕ}

private theorem growth (N y : ℝ) (j : ℕ) :
    y + ∑ i ∈ Finset.range j, 2*(y*(1+2/N)^i)/N = y*(1+2/N)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ,← add_assoc,ih,pow_succ]
    ring

theorem prefix_bound (M : Model d) (l : ℕ) : PrefixBound M l := by
  obtain ⟨Y,hY,hstep⟩ := prefix_step M l
  refine ⟨Y*exp (2*l),by positivity,?_⟩
  intro n k a η E ha hae hη hη' hn hk hE
  let N := population n
  let J := completed n l
  let b := fun i : ℕ => Y*η*(1+2/N)^i
  have hp : 0 < N := by unfold N population; positivity
  have h (j : ℕ) (hj : j ≤ J) : Through M n j a E (b j) := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      apply Through.weaken (hstep ha hae hη hη' hn hj hk hE b
        (fun i hi => ih i hi (hi.le.trans hj)))
      exact (growth N (Y*η) j).le
  have hJ : (J:ℝ) ≤ N*l := Nat.floor_le (by positivity)
  have he : (1+2/N)^J ≤ exp (2*l) := by
    apply (pow_le_pow_left₀ (by positivity : 0 ≤ (1:ℝ)+2/N)
      ((add_comm (1:ℝ) (2/N)).le.trans (Real.add_one_le_exp (2/N))) J).trans
    rw [← Real.exp_nat_mul,Real.exp_le_exp,← mul_div_assoc,div_le_iff₀ hp]
    linarith
  have hb : b J ≤ Y*exp (2*l)*η :=
    (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ Y*η)).trans_eq (by ring)
  intro f
  exact Through.weaken (h J le_rfl) hb (f := f)

end ParticleReview.Shrinking.Peak
