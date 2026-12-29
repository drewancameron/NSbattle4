module

public import ParticleBandBase
public import ParticleModerateCutoff
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # The cutoff one log unit before the tolerance exceeds twice the crossing rank

Above the population mesh, at the completed event `⌊N (log (1/δ) - 1)⌋` the
remaining weight is at least `e δ`. The crossing rank is asymptotically
`Z δ ≤ δ`, so twice the crossing rank is eventually at most `(5/2) δ < e δ`.
A current maximum strictly below `2 r` would force the completed strict rank
total at `(5/2) δ` to exceed its centre by at least `δ / 5`. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ}

/-- One log unit before the tolerance, the assigned weight is at least `e` times
the tolerance. Flooring the event index can only increase the weight. -/
theorem pre_cut_weight (n : ℕ) {x : ℝ} (hx0 : 0 < x) (hx : x ≤ exp (-1)) :
    exp 1 * x ≤ remainingWeight n (completed n (Real.log (1 / x) - 1)) := by
  have hN : 0 < population n := by unfold population; positivity
  have hl : Real.log x ≤ -1 := (log_le_iff_le_exp hx0).mpr hx
  have h0 : 0 ≤ Real.log (1 / x) - 1 := by rw [one_div, log_inv]; linarith
  have hk : (completed n (Real.log (1 / x) - 1) : ℝ) ≤ population n * (Real.log (1 / x) - 1) :=
    Nat.floor_le (mul_nonneg hN.le h0)
  have hq : (completed n (Real.log (1 / x) - 1) : ℝ) / ((n : ℝ) + 2) ≤
      Real.log (1 / x) - 1 := by
    rw [div_le_iff₀ (by positivity)]
    unfold population at hk
    linarith
  have hi : Real.log (1 / x) = -Real.log x := by rw [one_div, log_inv]
  calc exp 1 * x = exp (1 + Real.log x) := by rw [exp_add, exp_log hx0]
    _ ≤ remainingWeight n (completed n (Real.log (1 / x) - 1)) := by
      unfold remainingWeight
      refine exp_le_exp.mpr ?_
      rw [neg_div]
      linarith

/-- One log unit before the tolerance, the current maximum rank is at least
twice the crossing rank with probability tending to one. The comparison is
strict, so a maximum tied at twice the crossing rank is not exceptional. -/
theorem band_pre_cut (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      currentMass M n ω (completed n (Real.log (1 / δ n) - 1)) < 2 * r (t n)})
      atTop (𝓝 0) := by
  have hZ : M.evidence ≤ 1 := (integral_mono M.integrable_likelihood
    (integrable_const (1:ℝ)) M.likelihood_le_one).trans_eq (by simp)
  have hthin := thin_rank_total M hδ hd hbig (c := 5 / 2) (ε := 1 / 5)
    (by norm_num) (by norm_num)
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ hthin
  filter_upwards [(band_rank_ratio M hδ hd ht).eventually_le_const
      (show M.evidence < 5 / 4 by linarith),
    hd.eventually_le_const (exp_pos (-1))] with n hr he
  refine measureReal_mono ?_
  intro ω hω
  have hp := hδ n
  have hr' : r (t n) ≤ 5 / 4 * δ n := (div_le_iff₀ hp).mp hr
  have hw := pre_cut_weight n hp he
  have hb := (rankTotal_bridge (RefreshSchedule.gaussian M) (5 / 2 * δ n) n ω
    (completed n (Real.log (1 / δ n) - 1))).1.mp (by
      rw [RefreshSchedule.gaussian_currentMass]
      exact lt_of_lt_of_le hω (by linarith))
  have he' := mul_le_mul_of_nonneg_right Real.exp_one_gt_d9.le hp.le
  refine ⟨completed n (Real.log (1 / δ n) - 1), le_trans ?_ (le_abs_self _)⟩
  linarith

end ParticleReview.Shrinking
