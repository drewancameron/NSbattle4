module

public import ParticleWideInitialMoment
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Initial deficits at small positive cut times

In the G2T.19–21 initialization, the centered strict count has both signs.
Uniformly on the interval [h/2,h] its expected negative part is at least
a positive constant times √h, once the population is large enough for h.
The estimate applies to all widths on the row. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set NestedSampling EvidenceBounds
open scoped Topology
namespace ParticleReview.Growing.Wide

private theorem truncate_sq (x T : ℝ) (hT : 0 < T) :
    x^2 ≤ T * |x| + x^4/T^2 := by
  rcases le_total |x| T with hx|hx
  · apply le_add_of_le_of_nonneg _ (by positivity)
    simpa only [← sq, sq_abs] using mul_le_mul_of_nonneg_right hx (abs_nonneg x)
  apply le_add_of_nonneg_of_le (by positivity)
  rw [le_div_iff₀ (by positivity), show x^4 = x^2 * x^2 by ring]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simpa only [sq_abs] using pow_le_pow_left₀ hT.le hx 2

private theorem negative_lower {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hy : BB Y)
    {h : ℝ} (hh : 0 < h)
    (h0 : (∫ ω, Y ω ∂μ) = 0) (h2 : h/12 ≤ ∫ ω, Y ω ^ 2 ∂μ)
    (h4 : (∫ ω, Y ω ^ 4 ∂μ) ≤ 4*h^2) :
    1/1000 * Real.sqrt h ≤ ∫ ω, max (-Y ω) 0 ∂μ := by
  let T := 10 * Real.sqrt h
  have hT : 0 < T := by unfold T; positivity
  obtain ⟨C,hC⟩ := hy.bound
  have hi : Integrable Y μ := .of_bound hy.meas.aestronglyMeasurable _ (ae_of_all _ hC)
  have hip (m : ℕ) : Integrable (fun ω => Y ω ^ m) μ := by
    refine .of_bound (hy.meas.pow_const _).aestronglyMeasurable (C^m) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC ω) m
  have hle := integral_mono (hip 2)
    (show Integrable (fun ω => T * |Y ω| + Y ω^4/T^2) μ from
      (hi.abs.const_mul _).add ((hip 4).div_const _))
    (fun ω => truncate_sq (Y ω) T hT)
  rw [integral_add (hi.abs.const_mul _) ((hip 4).div_const _), integral_const_mul, integral_div] at hle
  have htail : (∫ ω, Y ω ^ 4 ∂μ) / T^2 ≤ h/25 := by
    refine (div_le_div_of_nonneg_right h4 (sq_nonneg _)).trans_eq ?_
    rw [show T^2 = 100*h by unfold T; rw [mul_pow, Real.sq_sqrt hh.le]; ring]
    field_simp
    norm_num
  have he (x : ℝ) : max (-x) 0 = (|x|-x)/2 := by
    rcases le_total x 0 with hx|hx
    · rw [abs_of_nonpos hx, max_eq_left (neg_nonneg.mpr hx)]
      ring
    rw [abs_of_nonneg hx, max_eq_right (neg_nonpos.mpr hx)]
    ring
  simp_rw [he]
  rw [integral_div, integral_sub hi.abs hi, h0, sub_zero]
  apply (mul_le_mul_iff_right₀ hT).mp
  unfold T at *
  linarith only [h2, hle, htail, Real.sq_sqrt hh.le, hh]

private theorem variance_bounds {h t : ℝ} (hh : h ∈ Ioc (0:ℝ) 1)
    (ht : t ∈ Icc (h/2) h) : r t * (1-r t) ∈ Icc (h/12) h := by
  have ht0 : 0 ≤ t := (half_pos hh.1).le.trans ht.1
  have ht1 : t ≤ 1 := ht.2.trans hh.2
  have hr : 0 < r t := Real.exp_pos _
  have hr1 : r t ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht0)
  have hr3 : 1/3 ≤ r t := by
    rw [r, Real.exp_neg, ← one_div (Real.exp t)]
    exact one_div_le_one_div_of_le (Real.exp_pos _) ((Real.exp_le_exp.mpr ht1).trans
      Real.exp_one_lt_three.le)
  have hgap : h/4 ≤ 1-r t := by
    have hle : r t ≤ 1 / (t+1) := by
      rw [r, Real.exp_neg, ← one_div (Real.exp t)]
      exact one_div_le_one_div_of_le (by positivity) (Real.add_one_le_exp t)
    have ht' : 1 / (t+1) ≤ 1 - t/2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith [ht.1]
  refine ⟨?_,?_⟩
  · have := hh.1
    exact (show h/12 = 1/3*(h/4) by ring).trans_le (mul_le_mul hr3 hgap (by positivity) hr.le)
  apply (mul_le_of_le_one_left (sub_nonneg.mpr hr1) hr1).trans
  unfold r
  linarith [Real.add_one_le_exp (-t), ht.2]

variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

theorem initial_negative_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ h ∈ Ioc (0:ℝ) 1, ∀ᶠ n in atTop, ∀ k : Width n, ∀ t ∈ Icc (h/2) h,
      c * Real.sqrt h ≤ ∫ ω, max (-centeredRecord S k ω 0
        (cutTest M (r t) (fun _ => 1))) 0 ∂runLaw M k := by
  refine ⟨1/1000, by norm_num, ?_⟩
  intro h hh
  have hh0 := hh.1
  filter_upwards [(population_tendsto.const_div_atTop 1).eventually_le_const
    (by positivity : (0:ℝ) < h^2)] with n hn k t ht
  have ht0 := (half_pos hh0).le.trans ht.1
  let f := cutTest M (r t) (fun _ => 1)
  have hf : Measurable f := measurable_const.ite (measurableSet_lt M.measurable_mass
    measurable_const) measurable_const
  have hm (x) : f x = 0 ∨ f x = 1 := by unfold f cutTest; split <;> simp
  have hb (x) : |f x| ≤ 1 := by rcases hm x with h|h <;> simp [h]
  have hi : Integrable f M.prior := .of_bound hf.aestronglyMeasurable _ (ae_of_all _ hb)
  have hr : 0 < r t := Real.exp_pos _
  have hr1 : r t ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht0)
  have he : (∫ x, f x ∂M.prior) = r t := (div_eq_one_iff_eq hr.ne').mp (fluidLiveMean_one M ht0)
  have hb' (x) : |f x - ∫ y, f y ∂M.prior| ≤ 1 := by
    rw [he]
    rcases hm x with hx|hx <;> rw [hx,abs_le] <;> constructor <;> linarith
  have he' : (∫ x, f x - ∫ y, f y ∂M.prior ∂M.prior) = 0 := by
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  have hv : (∫ x, (f x - ∫ y, f y ∂M.prior)^2 ∂M.prior) = r t * (1-r t) := by
    have heq (x) : (f x - r t)^2 = (1-2*r t) * f x + (r t)^2 := by
      rcases hm x with hx|hx <;> rw [hx] <;> ring
    simp_rw [he, heq]
    rw [integral_add (hi.const_mul _) (integrable_const _), integral_const_mul, he,
      integral_const, probReal_univ, one_smul]
    ring
  obtain ⟨h0,h2,h4⟩ := initial_moments S k hf hb' he' hv
  obtain ⟨hl,hu⟩ := variance_bounds hh ht
  have hY : BB (fun ω => centeredRecord S k ω 0 f) := by
    refine ⟨measurable_const.mul ((measurable_recordMean S k 0 hf).sub_const _),
      Real.sqrt (population n) * (1+1), ?_⟩
    intro ω
    rw [centeredRecord_zero, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), he]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    apply (abs_sub ..).trans
    rw [abs_of_pos hr]
    apply add_le_add _ hr1
    simpa [recordMean] using abs_recordMean_le S k ω 0 hb
  refine negative_lower (runLaw M k) hY hh0 h0 (hl.trans_eq h2.symm) (h4.trans ?_)
  nlinarith only [hn, pow_le_pow_left₀ (by positivity : 0 ≤ h/12) hl 2,
    pow_le_pow_left₀ ((by positivity : 0 ≤ h/12).trans hl) hu 2]

end ParticleReview.Growing.Wide
