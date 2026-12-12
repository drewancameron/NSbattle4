module

public import FluidCutoffPerturbation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Exact deterministic centering at the perturbed strict cutoff (G4.25) -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NestedSampling
variable {d : ℕ}

/-- Signed density of the excess over the constant-density part. Its support
is empty when the perturbed cutoff is below the fluid cutoff. -/
def cutoffErrorDensity (M : Model d) (t q : ℝ) : Point d → ℝ :=
  (M.mass ⁻¹' Ico (r t) q).indicator (fun x => (M.mass x)⁻¹ - (r t)⁻¹)

theorem cutoffErrorDensity_eq_zero (M : Model d) {t q : ℝ} (hq : q ≤ r t) :
    cutoffErrorDensity M t q = 0 := by
  funext x
  simp [cutoffErrorDensity, Ico_eq_empty_of_le hq]

theorem integrable_cutoffErrorDensity (M : Model d) (t q : ℝ) :
    Integrable (cutoffErrorDensity M t q) M.prior := by
  have hr : 0 < r t := Real.exp_pos _
  have hm : Measurable (cutoffErrorDensity M t q) :=
    (M.measurable_mass.inv.sub measurable_const).indicator (M.measurable_mass measurableSet_Ico)
  refine .of_bound hm.aestronglyMeasurable (r t)⁻¹ (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, cutoffErrorDensity]
  by_cases h : x ∈ M.mass ⁻¹' Ico (r t) q
  · rw [indicator_of_mem h]
    have hx : r t ≤ M.mass x := h.1
    rw [abs_of_nonpos (sub_nonpos.mpr (inv_anti₀ hr hx))]
    linarith [inv_nonneg.mpr (hr.le.trans hx)]
  · rw [indicator_of_notMem h, abs_zero]
    positivity

/-- The density identity holds pointwise, including both strict cut boundaries. -/
theorem recordDensity_mul_cutTest_exact (M : Model d) (t q : ℝ) (f : Point d → ℝ)
    (x : Point d) :
    recordDensity M t x * cutTest M q f x =
      (r t)⁻¹ * cutTest M q f x + cutoffErrorDensity M t q x * f x := by
  have hr : 0 < r t := Real.exp_pos _
  have hi : Real.exp t = (r t)⁻¹ := by simp [r, Real.exp_neg]
  by_cases hx : M.mass x < q
  · by_cases h : r t ≤ M.mass x
    · have hz := hr.trans_le h
      simp [recordDensity, hi, hz, min_eq_right (inv_anti₀ hr h), cutTest, hx,
        cutoffErrorDensity, h]
      ring
    · have hmin (hz : 0 < M.mass x) := inv_anti₀ hz (not_le.mp h).le
      by_cases hz : 0 < M.mass x
      · simp [recordDensity, hi, hz, min_eq_left (hmin hz), cutoffErrorDensity, h]
      · simp [recordDensity, hi, hz, cutoffErrorDensity, h]
  · simp [cutTest, hx, cutoffErrorDensity]

theorem fluidRecordMean_cutTest_exact (M : Model d) (t q : ℝ) {f : Point d → ℝ}
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    fluidRecordMean M t (cutTest M q f) =
      (r t)⁻¹ * (∫ x, cutTest M q f x ∂M.prior) +
        ∫ x, cutoffErrorDensity M t q x * f x ∂M.prior := by
  have hc : Integrable (cutTest M q f) M.prior :=
    (Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hb)).indicator
      (measurableSet_lt M.measurable_mass measurable_const)
  have he : Integrable (fun x => cutoffErrorDensity M t q x * f x) M.prior :=
    (integrable_cutoffErrorDensity M t q).mul_bdd hf.aestronglyMeasurable (ae_of_all _ hb)
  change (∫ x, recordDensity M t x * cutTest M q f x ∂M.prior) = _
  simp_rw [recordDensity_mul_cutTest_exact]
  rw [integral_add (hc.const_mul _) he, integral_const_mul]

/-- Stationarity for the full fixed number of attempts gives the physical test
in the principal term. The kernel remains only in the strip integral. -/
theorem fluidRecordMean_inflow_exact (M : Model d) (t q : ℝ) {f : Point d → ℝ}
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    fluidRecordMean M t (cutTest M q (replacementTest M q f)) =
      (r t)⁻¹ * (∫ x, cutTest M q f x ∂M.prior) +
        ∫ x, cutoffErrorDensity M t q x * replacementTest M q f x ∂M.prior := by
  have hP : Measurable (replacementTest M q f) := measurable_iterate_attemptTest M q M.T hf
  have hinv : (∫ x, cutTest M q (replacementTest M q f) x ∂M.prior) =
      ∫ x, cutTest M q f x ∂M.prior := by
    let S := {x | M.mass x < q}
    have hm : MeasurableSet S := measurableSet_lt M.measurable_mass measurable_const
    change (∫ x, S.indicator (replacementTest M q f) x ∂M.prior) =
      ∫ x, S.indicator f x ∂M.prior
    rw [integral_indicator hm, integral_indicator hm, integral_replacementTest_restrict M q hf hb]
  rw [fluidRecordMean_cutTest_exact M t q hP (abs_iterate_attemptTest_le M q M.T hb), hinv]

/-- The prior integral of the absolute density is the total variation norm of
the signed residual. Uniformity of the mass coordinate gives the factor 1/2. -/
theorem integral_abs_cutoffErrorDensity_le (M : Model d) (t : ℝ) {q : ℝ} (hq : q ≤ 1) :
    (∫ x, |cutoffErrorDensity M t q x| ∂M.prior) ≤ (q - r t)^2 / (2 * (r t)^2) := by
  have hr : 0 < r t := Real.exp_pos _
  rcases le_total q (r t) with h | h
  · rw [cutoffErrorDensity_eq_zero M h]
    simp only [Pi.zero_apply, abs_zero, integral_zero]
    positivity
  let F (a : ℝ) := |a⁻¹ - (r t)⁻¹|
  have hm : Measurable F := by unfold F; fun_prop
  have he (x) : |cutoffErrorDensity M t q x| =
      (M.mass ⁻¹' Ico (r t) q).indicator (fun x => F (M.mass x)) x := by
    by_cases hx : x ∈ M.mass ⁻¹' Ico (r t) q
    · simp only [cutoffErrorDensity, indicator_of_mem hx, F]
    · simp only [cutoffErrorDensity, indicator_of_notMem hx, abs_zero]
  simp_rw [he]
  rw [integral_indicator (M.measurable_mass measurableSet_Ico),
    ← setIntegral_map measurableSet_Ico hm.aestronglyMeasurable M.measurable_mass.aemeasurable,
    M.map_mass, Measure.restrict_restrict measurableSet_Ico,
    inter_eq_self_of_subset_left (Ico_subset_Ioo hr hq)]
  calc
    _ ≤ ∫ a in Ico (r t) q, (a - r t) / (r t)^2 := by
      have hi : IntegrableOn (fun a : ℝ => (a - r t) / (r t)^2) (Ico (r t) q) :=
        (show Continuous (fun a : ℝ => (a - r t) / (r t)^2) by fun_prop).integrableOn_Icc.mono_set
          Ico_subset_Icc_self
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hi ?_
      filter_upwards [ae_restrict_mem measurableSet_Ico] with a ha
      have ha₀ := hr.trans_le ha.1
      dsimp [F]
      rw [abs_of_nonpos (sub_nonpos.mpr (inv_anti₀ hr ha.1)), neg_sub]
      calc
        _ = (a - r t) / (r t * a) := by field_simp
        _ ≤ _ := div_le_div_of_nonneg_left (sub_nonneg.mpr ha.1) (by positivity)
          (by rw [sq]; exact mul_le_mul_of_nonneg_left ha.1 hr.le)
    _ = _ := by
      rw [integral_div, setIntegral_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le h,
        intervalIntegral.integral_sub ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _) intervalIntegrable_const,
        integral_id, intervalIntegral.integral_const, smul_eq_mul]
      ring

theorem abs_fluidRecordMean_inflow_sub_prior_le (M : Model d) (t : ℝ) {q : ℝ}
    (hq : q ≤ 1) {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    |fluidRecordMean M t (cutTest M q (replacementTest M q f)) -
      (r t)⁻¹ * (∫ x, cutTest M q f x ∂M.prior)| ≤ (q - r t)^2 / (2 * (r t)^2) * C := by
  rw [fluidRecordMean_inflow_exact M t q hf hb, add_sub_cancel_left, ← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le ((integrable_cutoffErrorDensity M t q).abs.mul_const C)
    (ae_of_all _ fun x => ?_)).trans
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (integral_abs_cutoffErrorDensity_le M t hq)
      ((abs_nonneg _).trans (hb 0))
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_iterate_attemptTest_le M q M.T hb x) (abs_nonneg _)

end NestedSampling
