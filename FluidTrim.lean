module

public import KernelInvariance
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Strict trimming and invariance of the deterministic live law -/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace NestedSampling
variable {d : ℕ}

theorem fluidLiveMean_eq_setIntegral (M : Model d) (t : ℝ) (f : Point d → ℝ) :
    fluidLiveMean M t f = (∫ x in {x | M.mass x < r t}, f x ∂M.prior) / r t := by
  unfold fluidLiveMean
  rw [← integral_indicator (measurableSet_lt M.measurable_mass measurable_const)]
  rfl

/-- Strict trimming of the historical record at its deterministic cutoff is the live law. -/
theorem fluidRecordMean_cutTest (M : Model d) (t : ℝ) (f : Point d → ℝ) :
    fluidRecordMean M t (cutTest M (r t) f) = fluidLiveMean M t f := by
  have hi : (r t)⁻¹ = Real.exp t := by simp [r, Real.exp_neg]
  rw [fluidRecordMean, fluidLiveMean, div_eq_mul_inv, hi, mul_comm, ← integral_const_mul]
  apply integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : M.mass x < r t
  · have hmin (h : 0 < M.mass x) : Real.exp t ≤ (M.mass x)⁻¹ := hi ▸ inv_anti₀ h hx.le
    by_cases h : 0 < M.mass x
    · simp [cutTest, hx, h, min_eq_left (hmin h)]
    · simp [cutTest, hx, h]
  · simp [cutTest, hx]

/-- The normalized live law has unit mass at every nonnegative time. -/
theorem fluidLiveMean_one (M : Model d) {t : ℝ} (ht : 0 ≤ t) :
    fluidLiveMean M t (fun _ => 1) = 1 := by
  have hrt : 0 < r t := Real.exp_pos _
  have hrle : r t ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  rw [fluidLiveMean_eq_setIntegral, setIntegral_one_eq_measureReal]
  change M.prior.real (M.mass ⁻¹' Iio (r t)) / r t = 1
  rw [← map_measureReal_apply M.measurable_mass measurableSet_Iio, M.map_mass,
    measureReal_def, Measure.restrict_apply measurableSet_Iio, Iio_inter_Ioo, min_eq_left hrle,
    Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hrt.le, div_self hrt.ne']

/-- The fixed-length replacement under the current deterministic constraint preserves
the live mean at that time. -/
theorem fluidLiveMean_replacementTest (M : Model d) (t : ℝ) {f : Point d → ℝ}
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    fluidLiveMean M t (replacementTest M (r t) f) = fluidLiveMean M t f := by
  rw [fluidLiveMean_eq_setIntegral, fluidLiveMean_eq_setIntegral, integral_replacementTest_restrict M _ hf hb]


/-- Integrating the strict moving cutoff at a fixed mass gives its accumulated record weight. -/
private theorem integral_moving_cut_weight {t z : ℝ} (ht : 0 ≤ t) (hz : z ≤ 1) :
    (∫ s in Ioc 0 t, if z < r s then Real.exp s else 0) =
      (if 0 < z then min (Real.exp t) z⁻¹ else Real.exp t) - 1 := by
  by_cases h : 0 < z
  · let u := -Real.log z
    have hu : 0 ≤ u := neg_nonneg.mpr (Real.log_nonpos h.le hz)
    have hcut (s : ℝ) : z < r s ↔ s < u := by
      rw [r, ← Real.log_lt_iff_lt_exp h]
      exact lt_neg
    have hfun : (fun s => if z < r s then Real.exp s else 0) = (Iio u).indicator Real.exp := by
      funext s
      simp [indicator, hcut]
    rw [hfun, setIntegral_indicator measurableSet_Iio,
      setIntegral_congr_set (Filter.EventuallyEqSet.inter Filter.EventuallyEq.rfl Iio_ae_eq_Iic),
      Ioc_inter_Iic, ← intervalIntegral.integral_of_le (le_min ht hu), integral_exp, Real.exp_zero,
      ite_eq_left h]
    simp [u, Real.exp_monotone.map_min, Real.exp_neg, Real.exp_log h]
  · have hcut (s : ℝ) : z < r s := (le_of_not_gt h).trans_lt (Real.exp_pos _)
    simp only [hcut, ite_true, ite_eq_right h]
    rw [← intervalIntegral.integral_of_le ht, integral_exp, Real.exp_zero]

private theorem weak_inflow (M : Model d) {t : ℝ} (ht : 0 ≤ t) {f : Point d → ℝ}
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    IntervalIntegrable (fun s => fluidLiveMean M s (replacementTest M (r s) f)) volume 0 t ∧
    fluidRecordMean M t f = (∫ x, f x ∂M.prior) +
      ∫ s in 0..t, fluidLiveMean M s (replacementTest M (r s) f) := by
  let K := fun (s : ℝ) (x : Point d) => (if M.mass x < r s then Real.exp s else 0) * f x
  have hK : Measurable (Function.uncurry K) := (Measurable.ite
    (measurableSet_lt (M.measurable_mass.comp measurable_snd)
      (Real.measurable_exp.comp measurable_fst.neg))
    (Real.measurable_exp.comp measurable_fst) measurable_const).mul (hf.comp measurable_snd)
  have hKI : Integrable (Function.uncurry K) ((volume.restrict (Ioc 0 t)).prod M.prior) := by
    apply Integrable.of_bound hK.aestronglyMeasurable (Real.exp t * C)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ := volume) measurableSet_Ioc)] with z hz
    change |(if M.mass z.2 < r z.1 then Real.exp z.1 else 0) * f z.2| ≤ Real.exp t * C
    by_cases hx : M.mass z.2 < r z.1
    · rw [ite_eq_left hx, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (Real.exp_le_exp.mpr hz.2) (hb _) (abs_nonneg _) (Real.exp_pos _).le
    · simp [hx, mul_nonneg (Real.exp_pos _).le ((abs_nonneg _).trans (hb z.2))]
  have hmean (s : ℝ) : fluidLiveMean M s f = ∫ x, K s x ∂M.prior := by
    have hinv : (r s)⁻¹ = Real.exp s := by simp [r, Real.exp_neg]
    rw [fluidLiveMean, div_eq_mul_inv, hinv, mul_comm, ← integral_const_mul]
    apply integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : M.mass x < r s <;> simp [cutTest, K, hx]
  have hI : Integrable f M.prior := .of_bound hf.aestronglyMeasurable C (ae_of_all _ hb)
  refine ⟨?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    simp only [fluidLiveMean_replacementTest M _ hf hb, hmean]
    exact hKI.integral_prod_left
  · simp only [fluidLiveMean_replacementTest M _ hf hb, intervalIntegral.integral_of_le ht, hmean]
    have hsec : Integrable (fun x => ∫ s in Ioc 0 t, K s x) M.prior := hKI.integral_prod_right
    rw [integral_integral_swap hKI, ← integral_add hI hsec]
    apply integral_congr_ae (ae_of_all _ fun x => ?_)
    change (if 0 < M.mass x then min (Real.exp t) (M.mass x)⁻¹ else Real.exp t) * f x =
      f x + ∫ s in Ioc 0 t, (if M.mass x < r s then Real.exp s else 0) * f x
    rw [integral_mul_const, integral_moving_cut_weight ht (M.mass_lt_one x).le]
    ring

/-- The scalar replacement inflow is integrable in time on bounded positive-time intervals. -/
theorem intervalIntegrable_fluidInflow (M : Model d) {t : ℝ} (ht : 0 ≤ t) {f : Point d → ℝ}
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    IntervalIntegrable (fun s => fluidLiveMean M s (replacementTest M (r s) f)) volume 0 t :=
  (weak_inflow M ht hf hb).1

/-- The deterministic record solves the weak inflow equation for every bounded Borel test.
The mean inflow at time s uses the replacement operator constrained at r(s). -/
theorem fluidRecordMean_eq_prior_add_inflow (M : Model d) {t : ℝ} (ht : 0 ≤ t) {f : Point d → ℝ}
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    fluidRecordMean M t f = (∫ x, f x ∂M.prior) +
      ∫ s in 0..t, fluidLiveMean M s (replacementTest M (r s) f) :=
  (weak_inflow M ht hf hb).2

end NestedSampling
