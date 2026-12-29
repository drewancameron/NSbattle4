module

public import ParticleBandProjectionInitial
public import ParticleBandPhaseTaylor
import all ParticleMeshJointInitial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Initial characteristic factor of projected strict cuts

One centred initial draw of the projected cuts at ranks `u i * a`, read at
frequency `c / sqrt (N a)`. The first absolute deviation of the factor from
one is of order `sqrt a / sqrt N`, and the `N`th power of its prior mean
tends to the Gaussian factor with variance `bandProjectedVar u w`.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking
variable {d m : ℕ} (M : Model d) (u w : Fin m → ℝ)

/-- Characteristic factor of one centred initial draw of the projected cuts. -/
def bandPhaseFactor (a c : ℝ) (n : ℕ) (y : Point d) : ℂ :=
  Complex.exp (((c / Real.sqrt (population n * a)) * bandProjectedInitial M u w a y : ℝ) *
    Complex.I)

theorem bandPhaseFactor_measurable (a c : ℝ) (n : ℕ) :
    Measurable (bandPhaseFactor M u w a c n) :=
  Complex.continuous_exp.measurable.comp
    ((Complex.continuous_ofReal.measurable.comp
      ((bandProjectedInitial_measurable M u w a).const_mul _)).mul_const _)

theorem bandPhaseFactor_norm (a c : ℝ) (n : ℕ) (y : Point d) :
    ‖bandPhaseFactor M u w a c n y‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem bandPhaseFactor_norm_le (a c : ℝ) (n : ℕ) (y : Point d) :
    ‖bandPhaseFactor M u w a c n y‖ ≤ 1 :=
  (bandPhaseFactor_norm M u w a c n y).le

theorem bandPhaseFactor_sub_one (a c : ℝ) (n : ℕ) (y : Point d) :
    ‖bandPhaseFactor M u w a c n y - 1‖ ≤
      |c / Real.sqrt (population n * a)| * |bandProjectedInitial M u w a y| := by
  rw [bandPhaseFactor, mul_comm _ Complex.I, ← abs_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq (Real.norm_eq_abs _)

theorem bandPhaseFactor_integral_norm_le (a c : ℝ) (n : ℕ) :
    ‖∫ y, bandPhaseFactor M u w a c n y ∂M.prior‖ ≤ 1 := by
  simpa using norm_integral_le_of_norm_le_const (μ := M.prior)
    (ae_of_all _ fun y => bandPhaseFactor_norm_le M u w a c n y)

/-- First absolute deviation on one row, for a rank in `(0,1]`. -/
theorem bandPhaseFactor_deviation (hu : ∀ i, u i ∈ Ioc (0 : ℝ) 1) {a : ℝ}
    (ha : a ∈ Ioc (0 : ℝ) 1) (c : ℝ) (n : ℕ) :
    Real.sqrt (population n) * (∫ y, ‖bandPhaseFactor M u w a c n y - 1‖ ∂M.prior) ≤
      2 * (∑ i, |w i|) * |c| * Real.sqrt a := by
  have ha' : a ∈ Icc (0 : ℝ) 1 := ⟨ha.1.le, ha.2⟩
  have hN : 0 < population n := by unfold population; positivity
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha.1
  have hsN : 0 < Real.sqrt (population n) := Real.sqrt_pos.mpr hN
  have hi : Integrable (fun y => |bandProjectedInitial M u w a y|) M.prior :=
    Integrable.of_bound
      (continuous_abs.measurable.comp (bandProjectedInitial_measurable M u w a)).aestronglyMeasurable
      (2 * ∑ i, |w i|) (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_abs]
        exact bandProjectedInitial_bound M u w hu ha' y)
  have h1 : (∫ y, ‖bandPhaseFactor M u w a c n y - 1‖ ∂M.prior) ≤
      |c / Real.sqrt (population n * a)| * (2 * (∑ i, |w i|) * a) := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hi.const_mul _)
      (ae_of_all _ fun y => bandPhaseFactor_sub_one M u w a c n y)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (bandProjectedInitial_abs M u w hu ha') (abs_nonneg _)
  refine (mul_le_mul_of_nonneg_left h1 hsN.le).trans_eq ?_
  rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (mul_pos hN ha.1)), Real.sqrt_mul hN.le,
    show 2 * (∑ i, |w i|) * a = 2 * (∑ i, |w i|) * (Real.sqrt a * Real.sqrt a) by
      rw [Real.mul_self_sqrt ha.1.le]]
  field_simp

/-- Power comparison on one row. The two side conditions hold eventually
when the scaled rank diverges. -/
theorem bandPhaseFactor_power_bound (hu : ∀ i, u i ∈ Ioc (0 : ℝ) 1) {a : ℝ}
    (ha : a ∈ Ioc (0 : ℝ) 1) (c : ℝ) (n : ℕ)
    (hs : |c / Real.sqrt (population n * a)| * (2 * ∑ i, |w i|) ≤ 1)
    (hsmall : (c / Real.sqrt (population n * a))^2 * (bandProjectedVar u w * a) ≤ 1) :
    ‖(∫ y, bandPhaseFactor M u w a c n y ∂M.prior)^(n+2) -
        (Real.exp (-(c^2/2) * bandProjectedVar u w) : ℂ)‖ ≤
      4 * c^2 * ((∑ i, w i * u i)^2 * a +
        (|c / Real.sqrt (population n * a)| * (2 * ∑ i, |w i|) +
          (c / Real.sqrt (population n * a))^2 * (bandProjectedVar u w * a)) *
            bandProjectedVar u w) := by
  have ha' : a ∈ Icc (0 : ℝ) 1 := ⟨ha.1.le, ha.2⟩
  have hN : 0 < population n := by unfold population; positivity
  have hV := bandProjectedVar_nonneg u w hu
  have hc : ((n+2 : ℕ) : ℝ) = population n := by simp [population]
  have hW : 0 ≤ 2 * ∑ i, |w i| := by positivity
  have hφ := bandPhaseFactor_integral_norm_le M u w a c n
  set V := bandProjectedVar u w
  set t := c / Real.sqrt (population n * a) with ht
  have ht2 : t^2 * (population n * a) = c^2 := by
    rw [ht, div_pow, Real.sq_sqrt (mul_pos hN ha.1).le]
    exact div_mul_cancel₀ _ (mul_pos hN ha.1).ne'
  have h : ‖(∫ y, bandPhaseFactor M u w a c n y ∂M.prior) -
      (Real.exp (-(t^2/2) * (V * a)) : ℂ)‖ ≤
      4 * |t|^2 * (|(∫ y, (bandProjectedInitial M u w a y)^2 ∂M.prior) - V * a| +
        (|t| * (2 * ∑ i, |w i|) + |t|^2 * (V * a)) * (V * a)) :=
    band_phase_initial (μ := M.prior) (t := t) (s := |t|) (b := V * a)
      (bandProjectedInitial_measurable M u w a) hW
      (bandProjectedInitial_bound M u w hu ha') (bandProjectedInitial_zero M u w hu ha')
      le_rfl hs (mul_nonneg hV ha.1.le) (by rwa [sq_abs])
  rw [bandProjectedInitial_sq M u w hu ha', sq_abs] at h
  have he : (Real.exp (-(c^2/2) * V) : ℂ) =
      ((Real.exp (-(t^2/2) * (V * a)) : ℝ) : ℂ)^(n+2) := by
    rw [← Complex.ofReal_pow, ← Real.exp_nat_mul, hc, ← ht2]
    congr 2
    ring
  have hexp : ‖((Real.exp (-(t^2/2) * (V * a)) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by
      nlinarith only [mul_nonneg (sq_nonneg t) (mul_nonneg hV ha.1.le)])
  rw [he]
  refine (diff_pow_le hφ hexp (n+2)).trans ?_
  rw [hc]
  refine (mul_le_mul_of_nonneg_left h hN.le).trans_eq ?_
  rw [show V * a - ((∑ i, w i * u i) * a)^2 - V * a = -((∑ i, w i * u i) * a)^2 by ring,
    abs_neg, abs_of_nonneg (sq_nonneg _), ← ht2]
  ring

private theorem band_rank_mem {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (hs : Tendsto (fun n => population n * a n) atTop atTop) :
    ∀ᶠ n in atTop, a n ∈ Ioc (0 : ℝ) 1 := by
  filter_upwards [hs.eventually_gt_atTop 0, ha.eventually_le_const zero_lt_one] with n h1 h2
  have hN : 0 < population n := by unfold population; positivity
  exact ⟨(mul_pos_iff_of_pos_left hN).mp h1, h2⟩

/-- The summed first absolute deviation of the initial factors is negligible
on the root-population scale. -/
theorem bandPhaseFactor_deviation_tendsto (hu : ∀ i, u i ∈ Ioc (0 : ℝ) 1) {a : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 0))
    (hs : Tendsto (fun n => population n * a n) atTop atTop) (c : ℝ) :
    Tendsto (fun n => Real.sqrt (population n) *
      (∫ y, ‖bandPhaseFactor M u w (a n) c n y - 1‖ ∂M.prior)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n => 2 * (∑ i, |w i|) * |c| * Real.sqrt (a n)) atTop (𝓝 0) := by
    have h := ((Real.continuous_sqrt.tendsto 0).comp ha).const_mul (2 * (∑ i, |w i|) * |c|)
    rwa [Real.sqrt_zero, mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun n =>
    mul_nonneg (Real.sqrt_nonneg _) (integral_nonneg fun _ => norm_nonneg _)) ?_ hlim
  filter_upwards [band_rank_mem ha hs] with n hn
  exact bandPhaseFactor_deviation M u w hu hn c n

/-- The product of the `N` initial factors tends to the Gaussian factor. -/
theorem bandPhaseFactor_power_tendsto (hu : ∀ i, u i ∈ Ioc (0 : ℝ) 1) {a : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 0))
    (hs : Tendsto (fun n => population n * a n) atTop atTop) (c : ℝ) :
    Tendsto (fun n => (∫ y, bandPhaseFactor M u w (a n) c n y ∂M.prior)^(n+2)) atTop
      (𝓝 (Real.exp (-(c^2/2) * bandProjectedVar u w) : ℂ)) := by
  have ht : Tendsto (fun n => c / Real.sqrt (population n * a n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hs)
  have h1 : Tendsto (fun n => |c / Real.sqrt (population n * a n)| * (2 * ∑ i, |w i|))
      atTop (𝓝 0) := by
    have h := ht.abs.mul_const (2 * ∑ i, |w i|)
    rwa [abs_zero, zero_mul] at h
  have h2 : Tendsto (fun n => (c / Real.sqrt (population n * a n))^2 *
      (bandProjectedVar u w * a n)) atTop (𝓝 0) := by
    have h := (ht.pow 2).mul (ha.const_mul (bandProjectedVar u w))
    convert h using 2
    ring
  have hlim : Tendsto (fun n => 4 * c^2 * ((∑ i, w i * u i)^2 * a n +
      (|c / Real.sqrt (population n * a n)| * (2 * ∑ i, |w i|) +
        (c / Real.sqrt (population n * a n))^2 * (bandProjectedVar u w * a n)) *
          bandProjectedVar u w)) atTop (𝓝 0) := by
    have h := ((ha.const_mul ((∑ i, w i * u i)^2)).add
      ((h1.add h2).mul_const (bandProjectedVar u w))).const_mul (4 * c^2)
    convert h using 2
    ring
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim)
  filter_upwards [band_rank_mem ha hs, h1.eventually_le_const zero_lt_one,
    h2.eventually_le_const zero_lt_one] with n hn h3 h4
  exact bandPhaseFactor_power_bound M u w hu hn c n h3 h4

end ParticleReview.Shrinking
