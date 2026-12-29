module

public import ParticleTimeDoubleLog

/-! # A moment condition for the double logarithm tail

One extra power in Markov's inequality absorbs the moment constant
at all sufficiently large thresholds.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Filter NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

/-- All positive moments of log(1 + |log L|) imply the prior tail bound. -/
theorem priorDoubleLogTail_of_moments
    (hi : ∀ p : ℝ, 0 < p → Integrable
      (fun x => (log (1+|log (M.likelihood x)|)) ^ p) M.prior) :
    PriorDoubleLogTail M := by
  intro p hp
  let f (x : Point d) := (log (1+|log (M.likelihood x)|)) ^ (p+1)
  have hn (x) : 0 ≤ f x :=
    rpow_nonneg (log_nonneg (le_add_of_nonneg_right (abs_nonneg _))) _
  filter_upwards [eventually_gt_atTop (1:ℝ),
    tendsto_log_atTop.eventually_ge_atTop (∫ x, f x ∂M.prior)] with z hz hC
  have hl := log_pos hz
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hn)
    (hi (p+1) (by positivity)) ((log z)^(p+1))
  refine le_trans (b := M.prior.real {x | (log z)^(p+1) ≤ f x}) (measureReal_mono ?_) ?_
  · exact fun x hx => rpow_le_rpow hl.le (log_le_log (zero_lt_one.trans hz)
      (hx.trans (le_add_of_nonneg_left zero_le_one))) (by positivity : 0 ≤ p+1)
  · apply (le_div_iff₀' (rpow_pos_of_pos hl p)).mpr
    apply le_of_mul_le_mul_left _ hl
    simpa only [rpow_add hl, rpow_one, one_mul, mul_one, mul_comm, mul_assoc, mul_left_comm] using hm.trans hC

end ParticleReview.Shrinking
