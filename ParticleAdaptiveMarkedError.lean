module

public import ParticleAdaptiveMarked
public import ParticleAdaptiveMarkedMap
public import ParticleAdaptiveMarkedTrim

/-! # Uniform comparison for the adaptive completed total

The live residual enters only through its absolute time integral. The
comparison holds on each stream, including the last partial mesh cell. -/

@[expose] public section
noncomputable section
open MeasureTheory Real Set NestedSampling
open scoped Interval
namespace ParticleReview.AdaptiveRule

variable {d : ℕ} {M : Model d} {H : ℝ} (A : AdaptiveRule M)

private theorem weight_le_abs {s x : ℝ} (hs : 0 ≤ s) : |r s * x| ≤ |x| := by
  rw [abs_mul, abs_of_pos (show 0 < r s from exp_pos _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr hs))

theorem borelTotalMap_error (hH : 0 ≤ H) (n : ℕ) (ω : Noise M.toSamplerData n)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    (w : LimitPaths H (Fin 3)) {E : ℝ}
    (hx : ∀ s : ClockInterval H, |A.centeredRecord n ω s f - w s 0| ≤ E)
    (hc : ∀ s : ClockInterval H, |A.centeredRecord n ω s (cutTest M (r s) f) - w s 1| ≤ E)
    (hu : ∀ s : ClockInterval H, |A.unitCutValue n ω s - w s 2| ≤ E)
    (t : ClockInterval H) :
    |A.markedFluctuation n ω t f - borelTotalMap M hH f hf hb w t| ≤
      2 * B / sqrt (population n) + (1 + H*(2+B)) * E +
        ∫ s in Ioc 0 H, |A.liveResidual n f ω s| := by
  let g (s : ℝ) := r s * (A.centeredRecord n ω s f - A.markedLiveFluctuation n ω s f)
  let v (s : ℝ) := r s * A.liveResidual n f ω s
  let p := borelTotalIntegrand M f w
  have hB := (abs_nonneg _).trans (hb 0)
  have hE := (abs_nonneg _).trans (hx t)
  have hdiff (s : ℝ) (hs : s ∈ Ι 0 (t:ℝ)) : ‖g s + v s - p s‖ ≤ (2+B)*E := by
    rw [uIoc_of_le t.2.1] at hs
    let u : ClockInterval H := ⟨s,hs.1.le,hs.2.trans t.2.2⟩
    have he : g s + v s - p s =
        r s * ((A.centeredRecord n ω u f - w u 0) -
          (A.centeredRecord n ω u (cutTest M (r u) f) - w u 1) +
          tau M (r u) f * (A.unitCutValue n ω u - w u 2)) := by
      simp only [g, v, p, borelTotalIntegrand, markedLiveFluctuation, liveResidual,
        liveTraceCoeff, ite_eq_left hs.1, pathValue, dite_eq_left u.2, u]
      ring
    rw [he, Real.norm_eq_abs]
    apply (weight_le_abs hs.1.le).trans
    apply (abs_add_le ..).trans
    rw [abs_mul]
    exact (add_le_add ((abs_sub ..).trans (add_le_add (hx u) (hc u)))
      (mul_le_mul (trace_bound M hs.1 hb) (hu u) (abs_nonneg _) hB)).trans_eq (by ring)
  obtain ⟨hg,hmesh⟩ := A.marked_completed_projection n ω hf hb t.2.1
  have hv : IntervalIntegrable v volume 0 (t:ℝ) :=
    A.intervalIntegrable_weighted_liveResidual n ω t.2.1 hf hb
  have hp : IntervalIntegrable p volume 0 (t:ℝ) := borelTotalMap_intervalIntegrable M f hf hb w t
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun s => g s + v s - p s) hdiff
  change IntervalIntegrable g volume 0 (t:ℝ) at hg
  rw [sub_zero, abs_of_nonneg t.2.1, intervalIntegral.integral_sub (hg.add hv) hp,
    intervalIntegral.integral_add hg hv, Real.norm_eq_abs] at hi
  have herr := hi.trans (mul_le_mul_of_nonneg_left t.2.2 (by positivity))
  have hr : |∫ s in 0..(t:ℝ), v s| ≤ ∫ s in Ioc 0 H, |A.liveResidual n f ω s| :=
    A.abs_integral_weighted_liveResidual_le n ω t.2 hf hb
  have hfirst := (weight_le_abs (x := A.centeredRecord n ω t f - w t 0) t.2.1).trans (hx t)
  rw [borelTotalMap_apply, ← intervalIntegral.integral_of_le t.2.1]
  apply (abs_sub_le ..).trans
  apply (add_le_add hmesh ?_).trans_eq (add_assoc _ _ _).symm
  change |(r t * A.centeredRecord n ω t f + ∫ s in 0..(t:ℝ), g s) -
    (r t * w t 0 + ∫ s in 0..(t:ℝ), p s)| ≤ _
  rw [add_sub_add_comm, ← mul_sub, show (∫ s in 0..(t:ℝ), g s) - (∫ s in 0..(t:ℝ), p s) =
    ((∫ s in 0..(t:ℝ), g s) + (∫ s in 0..(t:ℝ), v s) - (∫ s in 0..(t:ℝ), p s)) -
    (∫ s in 0..(t:ℝ), v s) by ring]
  exact (abs_add_le ..).trans ((add_le_add hfirst
    ((abs_sub ..).trans (add_le_add herr hr))).trans_eq (by ring))

end ParticleReview.AdaptiveRule
