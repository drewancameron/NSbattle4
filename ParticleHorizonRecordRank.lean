module

public import RefreshRank
public import ExactCutoffCenter

/-! # Relative cutoff displacement from the strict record counts

A unit error in the mass coordinate can be large relative to the current
fluid mass. Compare the two cumulative counts before converting to mass.
For upward displacement, stop this comparison when the mass doubles.
The estimate is pathwise, including the fractional birth and all ties. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d}

private theorem fluid_unit_cut (M : Model d) (t : ℝ) {a : ℝ} (ha : a ∈ Icc 0 1) :
    fluidRecordMean M t (cutTest M a (fun _ => 1)) =
      exp t * a + ∫ x, cutoffErrorDensity M t a x ∂M.prior := by
  have hc : (∫ x, cutTest M a (fun _ => 1) x ∂M.prior) = a := by
    change (∫ x, {x | M.mass x < a}.indicator (1 : Point d → ℝ) x ∂M.prior) = a
    rw [integral_indicator_one (measurableSet_lt M.measurable_mass measurable_const),
      prior_mass_cut M ha]
  rw [fluidRecordMean_cutTest_exact M t a measurable_const (fun _ => abs_one.le), hc]
  simp [r, exp_neg]

/-- Above the fluid cutoff, the normalized mass displacement until
doubling is at most twice the excess fluid count. -/
private theorem fluid_unit_rise (M : Model d) (t : ℝ) {a : ℝ} (ha : a ∈ Icc 0 1)
    (hlo : r t ≤ a) (hhi : a ≤ 2 * r t) :
    exp t * (a - r t) ≤ 2 * (fluidRecordMean M t (cutTest M a (fun _ => 1)) - 1) := by
  have hr : 0 < r t := exp_pos _
  have he : exp t * r t = 1 := by simp [r, ← exp_add]
  have herr := abs_integral_le_integral_abs.trans (integral_abs_cutoffErrorDensity_le M t ha.2)
  have hsmall : (a - r t)^2 / (2 * (r t)^2) ≤ exp t * (a - r t) / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    calc
      _ ≤ ((a-r t)*r t) * 2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hlo)) (by norm_num)
      _ = _ := by linear_combination -2 * (a-r t) * r t * he
  rw [fluid_unit_cut M t ha]
  linarith only [he, (abs_le.mp (herr.trans hsmall)).1]

/-- The clipping acts on relative displacement. The population, schedule,
horizon and initial realization are unrestricted. -/
theorem clipped_relative_cutoff (S : RefreshSchedule M) (n : ℕ)
    (ω : Noise M.toSamplerData n) {t : ℝ} (ht : 0 ≤ t) :
    sqrt (population n) *
      min (exp t * |S.currentMass n ω (completed n t) - r t|) 1 ≤
      2 * S.strictCutError n ω t := by
  let q := S.currentMass n ω (completed n t)
  let G (a : ℝ) := S.recordAt n ω t (cutTest M a (fun _ => 1))
  let F (a : ℝ) := fluidRecordMean M t (cutTest M a (fun _ => 1))
  let U := sqrt (population n)
  let D := S.strictCutError n ω t
  have hU : 0 < U := sqrt_pos.mpr (by unfold population; positivity)
  have hq : q ∈ Icc 0 1 := S.currentMass_bounds n ω _
  have hr : r t ∈ Icc 0 1 := ⟨(exp_pos _).le, exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩
  have he : exp t * r t = 1 := by simp [r, ← exp_add]
  have rank (a : ℝ) : 1 ≤ G a ↔ q < a := S.one_le_recordAt_strictCut_iff n ω ht a
  have herr (a : ℝ) (ha : a ∈ Icc 0 1) : |G a - F a| ≤ D / U := by
    rw [le_div_iff₀' hU, ← abs_of_pos hU, ← abs_mul]
    apply le_ciSup (f := fun z : Icc (0:ℝ) 1 =>
      |S.centeredRecord n ω t (cutTest M z (fun _ => 1))|) _ ⟨a,ha⟩
    exact ⟨_,forall_mem_range.mpr fun z => S.abs_centeredRecord_le n ω ht
      (show Measurable (cutTest M z (fun _ => 1)) from
        measurable_one.indicator (measurableSet_lt M.measurable_mass measurable_const))
      (show ∀ x, |cutTest M z (fun _ => 1) x| ≤ 1 from fun x => by
        dsimp [cutTest]; split <;> norm_num)⟩
  change U * min (exp t * |q-r t|) 1 ≤ 2 * D
  rw [← le_div_iff₀' hU, mul_div_assoc]
  rcases lt_or_ge q (r t) with h | h
  · let a := (q + r t) / 2
    have hqa : q < a := by unfold a; linarith
    have har : a ≤ r t := by unfold a; linarith
    have ha : a ∈ Icc 0 1 := ⟨hq.1.trans hqa.le,har.trans hr.2⟩
    have hF : F a = exp t * a := by
      rw [show F a = _ from fluid_unit_cut M t ha, cutoffErrorDensity_eq_zero M har]
      simp
    apply (min_le_left ..).trans
    rw [abs_of_neg (sub_neg.mpr h)]
    have hG := (abs_le.mp (herr a ha)).2
    rw [hF] at hG
    unfold a at hG
    linarith only [hG, he, (rank a).mpr hqa]
  · let a := min q (2 * r t)
    have hlo : r t ≤ a := le_min h (by linarith [hr.1])
    have ha : a ∈ Icc 0 1 := ⟨hr.1.trans hlo,(min_le_left ..).trans hq.2⟩
    have hG : G a < 1 := lt_of_not_ge (fun h' => (not_lt.mpr (min_le_left ..)) ((rank a).mp h'))
    have hF : exp t * (a-r t) ≤ 2*(F a-1) := fluid_unit_rise M t ha hlo (min_le_right ..)
    apply le_trans _ (hF.trans (by linarith only [(abs_le.mp (herr a ha)).1, hG]))
    rcases le_total q (2 * r t) with hq' | hq'
    · rw [abs_of_nonneg (sub_nonneg.mpr h), show a = q from min_eq_left hq']
      exact min_le_left ..
    · rw [show a = 2 * r t from min_eq_right hq', two_mul, add_sub_cancel_right, he]
      exact min_le_right ..

end ParticleReview.Shrinking
