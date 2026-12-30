module

public import ParticleSectionFluid
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Exponential clock and continuous centering of the history

The geometric radius is exactly exponential on a slightly slower clock.
Conditional means are 2-Lipschitz in this clock for every unit bounded mark.
-/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Set Real
namespace ParticleReview.Growing

variable {n j : ℕ} {H : ℝ}

private theorem pop_pos (n : ℕ) : 0 < population n := by unfold population; positivity

private theorem mesh_le (hH : 0 ≤ H) (hj : j ≤ NestedSampling.completed n H) :
    j / population n ≤ H := by
  have hn := pop_pos n
  rw [div_le_iff₀ hn, mul_comm H]
  exact (Nat.cast_le.mpr hj).trans (Nat.floor_le (mul_nonneg hn.le hH))

private def slow (n j : ℕ) := j * log ((population n + 1) / population n)

private theorem slow_nonneg (n j : ℕ) : 0 ≤ slow n j := by
  have hn := pop_pos n
  exact mul_nonneg (Nat.cast_nonneg _) (log_nonneg ((one_le_div hn).mpr (by linarith)))

private theorem radius_slow (n j : ℕ) : radius n j = exp (-slow n j) := by
  have hn := pop_pos n
  rw [slow, exp_neg, exp_nat_mul, exp_log (by positivity), ← inv_pow, inv_div]
  rfl

private theorem slow_gap (hH : 0 ≤ H) (hj : j ≤ NestedSampling.completed n H) :
    j / population n - slow n j ∈ Icc (0:ℝ) (H / population n) := by
  have hn := pop_pos n
  have hp : 0 < (population n + 1) / population n := by positivity
  have hu := log_le_sub_one_of_pos hp
  have hl := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv,inv_div] at hl
  have hu' : log ((population n + 1) / population n) ≤ 1 / population n := by
    refine hu.trans_eq ?_
    field_simp
    ring
  have hl' : 1 / (population n + 1) ≤ log ((population n + 1) / population n) := by
    have he : population n / (population n + 1) - 1 = -(1 / (population n + 1)) := by
      field_simp
      ring
    linarith
  constructor
  · rw [slow, sub_nonneg, ← mul_one_div (j:ℝ)]
    exact mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg _)
  · calc
      _ ≤ j / population n - j * (1 / (population n + 1)) :=
        sub_le_sub_left (mul_le_mul_of_nonneg_left hl' (Nat.cast_nonneg _)) _
      _ = (j / population n) / (population n + 1) := by field_simp; ring
      _ ≤ _ := div_le_div₀ hH (mesh_le hH hj) hn (by linarith)

theorem radius_gap (hH : 0 ≤ H) (hj : j ≤ NestedSampling.completed n H) :
    |radius n j - exp (-(j:ℝ) / population n)| ≤ H / population n := by
  obtain ⟨hl,hu⟩ := slow_gap hH hj
  have he := sub_nonneg.mp hl
  rw [radius_slow, neg_div, abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (neg_le_neg he)))]
  calc
    _ = exp (-slow n j) * (1 - exp (slow n j - j / population n)) := by
      rw [mul_sub, mul_one, ← exp_add, neg_add_eq_sub]
      ring_nf
    _ ≤ 1 - exp (slow n j - j / population n) :=
      mul_le_of_le_one_left (sub_nonneg.mpr (exp_le_one_iff.mpr (sub_nonpos.mpr he)))
        (exp_le_one_iff.mpr (neg_nonpos.mpr (slow_nonneg n j)))
    _ ≤ _ := by linarith [add_one_le_exp (slow n j - j / population n)]

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z f : X → ℝ}

def sectionCenter (μ : Measure X) (z : X → ℝ) (t : ℝ) (f : X → ℝ) :=
  (∫ x, f x ∂μ) + ∫ s in (0:ℝ)..t, exp s * ∫ x in {x | z x < exp (-s)}, f x ∂μ

private def avg (μ : Measure X) (z f : X → ℝ) (s : ℝ) :=
  exp s * ∫ x in {x | z x < exp (-s)}, f x ∂μ

private theorem avg_change (hz : Measurable z) (hu : μ.map z = unitDraw)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    |avg μ z f s - avg μ z f t| ≤ 2 * (t - s) := by
  let A (u : ℝ) := {x | z x < exp (-u)}
  let F (u : ℝ) := ∫ x in A u, f x ∂μ
  have hm (u : ℝ) (hu' : 0 ≤ u) : μ.real (A u) = exp (-u) := by
    change μ.real (z ⁻¹' Iio (exp (-u))) = _
    rw [measureReal_def, ← Measure.map_apply hz measurableSet_Iio, hu,
      Mix.coin_true ⟨_,(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr hu')⟩,
      ENNReal.toReal_ofReal (exp_pos _).le]
  have ht := hs.trans hst
  have hi : Integrable f μ := .of_bound hf.aestronglyMeasurable _ (ae_of_all _ hb)
  have hsub : A t ⊆ A s := fun _ h => lt_of_lt_of_le h (exp_le_exp.mpr (neg_le_neg hst))
  have hA : MeasurableSet (A t) := measurableSet_lt hz measurable_const
  have hd : |F s - F t| ≤ exp (-s) - exp (-t) := by
    unfold F
    rw [← setIntegral_sdiff hA hi.integrableOn hsub, ← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) (fun x _ => hb x)).trans_eq ?_
    rw [measureReal_sdiff hsub hA, hm s hs, hm t ht, one_mul]
  have ht' : |F t| ≤ exp (-t) := by
    rw [← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) (fun x _ => hb x)).trans_eq ?_
    rw [hm t ht, one_mul]
  calc
    _ = |exp s * (F s - F t) - (exp t - exp s) * F t| := by
      change |exp s * F s - exp t * F t| = _
      congr 1
      ring
    _ ≤ exp s * (exp (-s) - exp (-t)) + (exp t - exp s) * exp (-t) := by
      have hp := sub_nonneg.mpr (exp_le_exp.mpr hst)
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (exp_pos s), abs_of_nonneg hp]
      exact add_le_add (mul_le_mul_of_nonneg_left hd (exp_pos _).le)
        (mul_le_mul_of_nonneg_left ht' hp)
    _ ≤ _ := by
      rw [mul_sub, sub_mul, ← exp_add, ← exp_add, ← exp_add, add_neg_cancel, add_neg_cancel,
        exp_zero]
      linarith [add_one_le_exp (s + -t)]

private theorem avg_continuous (hz : Measurable z) (hu : μ.map z = unitDraw)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    ContinuousOn (avg μ z f) (Ici 0) := by
  suffices LipschitzOnWith 2 (avg μ z f) (Ici 0) from this.continuousOn
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro s hs t ht
  rw [Real.dist_eq,Real.dist_eq]
  norm_num
  rcases le_total s t with h|h
  · rw [abs_sub_comm s,abs_of_nonneg (sub_nonneg.mpr h)]
    exact avg_change hz hu hf hb hs h
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
  exact avg_change hz hu hf hb ht h

private theorem inflow_eq_avg (μ : Measure X) (z f : X → ℝ) (n j : ℕ) :
    inflow μ z n j f = avg μ z f (slow n j) := by
  rw [inflow, radius_slow, div_eq_mul_inv, ← exp_neg, neg_neg, mul_comm]
  rfl

/-- Uniform quadrature error for all measurable marks bounded by one. -/
theorem fluid_gap (hz : Measurable z) (hu : μ.map z = unitDraw)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (hH : 0 ≤ H)
    (hj : j ≤ NestedSampling.completed n H) :
    |fluid μ z n j f / population n - sectionCenter μ z (j / population n) f| ≤
      2 * (H + 1) * H / population n := by
  let t (k : ℕ) := k / population n
  let η := 2 * (H+1) / population n
  have hn := pop_pos n
  have ht (k : ℕ) : 0 ≤ t k := div_nonneg (Nat.cast_nonneg _) hn.le
  have he (k : ℕ) : t (k+1) - t k = 1 / population n := by
    unfold t
    rw [Nat.cast_succ, ← sub_div, add_sub_cancel_left]
  have hm (k : ℕ) : t k ≤ t (k+1) := sub_nonneg.mp ((he k).symm ▸ (one_div_pos.mpr hn).le)
  have hi (k : ℕ) (_ : k < j) : IntervalIntegrable (avg μ z f) volume (t k) (t (k+1)) :=
    ContinuousOn.intervalIntegrable_of_Icc (hm k)
      ((avg_continuous hz hu hf hb).mono fun _ hx => (ht k).trans hx.1)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hi
  rw [show t 0 = 0 by simp [t]] at hsum
  rw [fluid, add_div, mul_div_cancel_left₀ _ hn.ne', sectionCenter, add_sub_add_left_eq_sub]
  change |(∑ i ∈ Finset.range j, inflow μ z n i f) / population n -
    ∫ s in (0:ℝ)..t j, avg μ z f s| ≤ _
  rw [← hsum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _k ∈ Finset.range j, η * (1 / population n) := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' := Finset.mem_range.mp hk
      have hslow := slow_gap hH (hk'.le.trans hj)
      have hc : inflow μ z n k f / population n =
          ∫ _s in t k..t (k+1), inflow μ z n k f := by
        rw [intervalIntegral.integral_const, smul_eq_mul, he]
        ring
      rw [hc, ← intervalIntegral.integral_sub intervalIntegrable_const (hi k hk'),
        ← Real.norm_eq_abs]
      apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := η) ?_).trans_eq
      · rw [he,abs_of_pos (one_div_pos.mpr hn)]
      intro s hs
      rw [uIoc_of_le (hm k)] at hs
      rw [Real.norm_eq_abs,inflow_eq_avg]
      have hkt : slow n k ≤ t k := sub_nonneg.mp hslow.1
      refine (avg_change hz hu hf hb (slow_nonneg n k) (hkt.trans hs.1.le)).trans ?_
      have hu' : t k - slow n k ≤ H / population n := hslow.2
      unfold η
      rw [mul_div_assoc, add_div]
      linarith [hs.2, he k]
    _ = η * t j := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; unfold t; ring
    _ ≤ η * H := mul_le_mul_of_nonneg_left (mesh_le hH hj) (by unfold η; positivity)
    _ = _ := by unfold η; ring

end ParticleReview.Growing
