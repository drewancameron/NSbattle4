module

public import ParticlePoolLimit
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # No uniform integrable envelope for conditional redraws

For the uniform rank law take the indicator of (0,t). At interior seeds
t < x < 1/2 use the cut 2x, forcing any envelope above t/(2x).
A sufficiently large finite pool already gives at least half this value.
The resulting logarithm rules out a fixed L¹ budget.
-/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Real Set
namespace ParticleReview.Pool

private def spike (t : ℝ) : ℝ → ℝ := (Ioo 0 t).indicator 1

private theorem spike_measurable (t : ℝ) : Measurable (spike t) :=
  measurable_const.indicator measurableSet_Ioo

private theorem spike_bounds (t x : ℝ) : spike t x ∈ Icc (0:ℝ) 1 := by
  by_cases h : x ∈ Ioo 0 t <;> simp [spike,h]

variable {t x : ℝ}

private theorem spike_mean (ht : 0 < t) (hu : t ≤ 1) : (∫ y, spike t y ∂unitDraw) = t := by
  rw [spike, integral_indicator_one measurableSet_Ioo, unitDraw,
    measureReal_restrict_apply' measurableSet_Ioo,
    inter_eq_self_of_subset_left (Ioo_subset_Ioo le_rfl hu), Real.volume_real_Ioo_of_le ht.le,
    sub_zero]

private theorem interior_mass (hx : 0 < x) (hu : x < 1/2) :
    mass unitDraw id (2*x) = 2*x := by
  change (∫ y, (Iio (2*x)).indicator (1 : ℝ → ℝ) y ∂unitDraw) = _
  have he : Iio (2*x) ∩ Ioo 0 1 = Ioo 0 (2*x) := by
    ext y
    simp only [mem_inter_iff,mem_Iio,mem_Ioo]
    constructor
    · rintro ⟨h,h',_⟩; exact ⟨h',h⟩
    · rintro ⟨h,h'⟩; exact ⟨h',h,by linarith⟩
  rw [integral_indicator_one measurableSet_Iio, unitDraw,
    measureReal_restrict_apply' measurableSet_Ioo,he,Real.volume_real_Ioo_of_le (by positivity),
    sub_zero]

private theorem interior_mean (ht : 0 < t) (hx : x ∈ Ioo t (1/2)) :
    sectionMean unitDraw id (2*x) (spike t) x = t / (2*x) := by
  have hp := ht.trans hx.1
  have he : (fun y => if id y < 2*x then spike t y else 0) = spike t := by
    funext y
    by_cases h : y ∈ Ioo 0 t
    · exact ite_eq_left (show id y < 2*x by unfold id; linarith [h.2,hx.1])
    · simp [spike,h]
  rw [sectionMean,interior_mass hp hx.2,ite_eq_right (by positivity : 2*x ≠ 0),he,
    spike_mean ht (by linarith [hx.1,hx.2])]

private theorem small_width (C : ℝ) :
    ∃ t : ℝ, 0 < t ∧ t < 1/2 ∧ 4*C < Real.log ((1/2)/t) := by
  let y := 4*|C|+1
  have hy : 0 < y := by unfold y; positivity
  refine ⟨(1/2)/Real.exp y, by positivity, div_lt_self (by norm_num)
    (Real.one_lt_exp_iff.mpr hy), ?_⟩
  rw [div_div_cancel₀ (by norm_num : (1/2:ℝ) ≠ 0), Real.log_exp]
  unfold y
  linarith [le_abs_self C]

private theorem spike_cost {C : ℝ} (ht : 0 < t) (hu : t < 1/2)
    (hc : 4*C < Real.log ((1/2)/t)) {D : ℝ → ℝ} (hi : Integrable D unitDraw)
    (h0 : ∀ x, 0 ≤ D x) (hd : ∀ x ∈ Ioo t (1/2), t / (2*x) / 2 ≤ D x) :
    C * (∫ y, spike t y ∂unitDraw) < ∫ y, D y ∂unitDraw := by
  rw [spike_mean ht (by linarith)]
  have he : (∫ y in Ioo t (1/2), t / 4 * y⁻¹ ∂unitDraw) =
      t / 4 * Real.log ((1/2)/t) := by
    rw [unitDraw, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_self_of_subset_left (Ioo_subset_Ioo ht.le (by norm_num)),
      integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu.le,
      integral_inv_of_pos ht (by norm_num)]
  apply lt_of_lt_of_le _ (setIntegral_le_integral (s := Ioo t (1/2)) hi (ae_of_all _ h0))
  calc
    _ < t / 4 * Real.log ((1/2)/t) := by nlinarith [mul_lt_mul_of_pos_left hc ht]
    _ = _ := he.symm
    _ ≤ _ := by
      refine integral_mono_of_nonneg ?_ hi.integrableOn ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
        have hp := ht.trans hy.1
        change 0 ≤ t / 4 * y⁻¹
        positivity
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
        refine Eq.trans_le ?_ (hd y hy)
        ring

/-- Even domination restricted to interior seeds forces arbitrarily
large ratios of the envelope integral to the test integral. -/
theorem no_section_envelope (C : ℝ) :
    ∃ f : ℝ → ℝ, Measurable f ∧ (∀ x, f x ∈ Icc (0:ℝ) 1) ∧
      ∀ D : ℝ → ℝ, Integrable D unitDraw → (∀ x, 0 ≤ D x) →
        (∀ a ∈ Ioc (0:ℝ) 1, ∀ x ∈ Ioo (0:ℝ) a, sectionMean unitDraw id a f x ≤ D x) →
        C * (∫ y, f y ∂unitDraw) < ∫ y, D y ∂unitDraw := by
  obtain ⟨t, ht, hu, hc⟩ := small_width C
  refine ⟨spike t, spike_measurable t, spike_bounds t, fun D hi h0 hd =>
    spike_cost ht hu hc hi h0 ?_⟩
  intro x hx
  have hp := ht.trans hx.1
  have h := hd (2*x) ⟨by positivity,by linarith [hx.2]⟩ x ⟨hp,by linarith⟩
  rw [interior_mean ht hx] at h
  exact (half_le_self (by positivity)).trans h

/-- Even when the envelope can depend on the pool size, its L¹ budget
cannot be uniform in that size. A single large enough finite pool
already forces the violation at this prescribed budget. -/
theorem no_uniform_pool_envelope (C : ℝ) :
    ∃ m : ℕ, 0 < m ∧ ∃ f : ℝ → ℝ, Measurable f ∧ (∀ x, f x ∈ Icc (0:ℝ) 1) ∧
      ∀ D : ℝ → ℝ, Integrable D unitDraw → (∀ x, 0 ≤ D x) →
        (∀ a ∈ Ioc (0:ℝ) 1, ∀ x ∈ Ioo (0:ℝ) a, op unitDraw m id a f x ≤ D x) →
        C * (∫ y, f y ∂unitDraw) < ∫ y, D y ∂unitDraw := by
  obtain ⟨t, ht, hu, hc⟩ := small_width C
  obtain ⟨m,hm⟩ := exists_nat_gt (1/t)
  have hm0 : 0 < (m:ℝ) := lt_trans (by positivity) hm
  refine ⟨m,by exact_mod_cast hm0,spike t,spike_measurable t,spike_bounds t,fun D hi h0 hd =>
    spike_cost ht hu hc hi h0 ?_⟩
  intro x hx
  have hp := ht.trans hx.1
  refine le_trans ?_ (hd (2*x) ⟨by positivity,by linarith [hx.2]⟩ x ⟨hp,by linarith⟩)
  have hh : hold m (2*x) ≤ 1/2 := by
    have he := hold_mass_le m (q := 2*x) ⟨by positivity,by linarith [hx.2]⟩
    have h1 : 1 / ((m:ℝ)+1) ≤ t := by
      rw [div_le_iff₀ (by positivity)]
      linarith [(div_lt_iff₀ ht).mp hm]
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < 2*x)).mp
    linarith [hx.1]
  have hb (y : ℝ) : |spike t y| ≤ 1 := by
    rw [abs_of_nonneg (spike_bounds t y).1]
    exact (spike_bounds t y).2
  have he := op_bias unitDraw m measurable_id (spike_measurable t) hb (2*x) x
  have hx0 : spike t x = 0 := indicator_of_notMem
    (show x ∉ Ioo 0 t from fun h => hx.1.not_ge h.2.le) _
  rw [interior_mass hp hx.2,interior_mean ht hx,hx0] at he
  linarith [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ t / (2*x))]

end ParticleReview.Pool
