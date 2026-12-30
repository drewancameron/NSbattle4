module

public import ParticleMixRandomTime
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # A fitted refresh probability and an explicit stopping clock

The feature is the rank computed on the target itself. The same calculation
works with either orientation of the physical coordinate. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling Filter Topology
namespace ParticleReview.Intrinsic
open Menu

variable {E : Type*} [MeasurableSpace E] {π : Measure E} {z L : E → ℝ} {a s : ℝ}

/-- Convert a desired remaining mass into the strict stopping tolerance. -/
def tolerance (a : ℝ) : ℝ := a * (2 - a) / (1 - a)^2

theorem tolerance_pos (ha : a ∈ Ioo (0:ℝ) 1) : 0 < tolerance a :=
  div_pos (mul_pos ha.1 (by linarith [ha.2])) (sq_pos_of_pos (sub_pos.mpr ha.2))

theorem uniform_cut (hz : Measurable z) (hu : π.map z = unitDraw) (ha : a ∈ Icc (0:ℝ) 1) :
    π.real {x | z x < a} = a ∧ (∫ x in {x | z x < a}, z x ∂π) = a^2/2 := by
  have h : Iio a ∩ Ioo 0 1 = Ioo 0 a := by
    ext x
    simp only [mem_inter_iff, mem_Iio, mem_Ioo]
    exact ⟨fun hx => ⟨hx.2.1,hx.1⟩,fun hx => ⟨hx.2,hx.1,hx.2.trans_le ha.2⟩⟩
  constructor
  · change π.real (z ⁻¹' Iio a) = a
    rw [← map_measureReal_apply hz measurableSet_Iio,hu,unitDraw,
      measureReal_restrict_apply measurableSet_Iio,h,Real.volume_real_Ioo_of_le ha.1,sub_zero]
  · change (∫ x in z ⁻¹' Iio a, (fun w : ℝ => w) (z x) ∂π) = _
    rw [← setIntegral_map measurableSet_Iio (show Measurable (fun w : ℝ => w) from measurable_id).aestronglyMeasurable hz.aemeasurable,
      hu,unitDraw,Measure.restrict_restrict measurableSet_Iio,h,
      ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le ha.1,integral_id]
    ring

/-- The strict cut has no contribution from a possible endpoint. -/
theorem rank_mean (hz : Measurable z) (hu : π.map z = unitDraw) (hs : 0 ≤ s) :
    cutMean π z z s = r s / 2 := by
  have h : 0 < r s := Real.exp_pos _
  rw [cutMean,(uniform_cut hz hu ⟨h.le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)⟩).2]
  field_simp

theorem crossing [IsProbabilityMeasure π] (hz : Measurable z) (hu : π.map z = unitDraw)
    (bz : ∀ x, z x ∈ Icc (0:ℝ) 1) (hL : ∀ x, L x = 1 - z x)
    (hμ : (∫ x, L x ∂π) = 1/2) (ha : a ∈ Ioo (0:ℝ) 1) :
    gapCentre π z L (tolerance a) (-Real.log a) = 0 := by
  have hi : Integrable z π := .of_bound hz.aestronglyMeasurable 1 (ae_of_all _ fun x =>
    by rw [Real.norm_eq_abs, abs_of_nonneg (bz x).1]; exact (bz x).2)
  have hc := uniform_cut hz hu (Ioo_subset_Icc_self ha)
  have hr : r (-Real.log a) = a := by rw [r,neg_neg,Real.exp_log ha.1]
  rw [gapCentre,hμ,cutMean,hr,funext hL,integral_sub (integrable_const 1) hi.integrableOn,
    setIntegral_const,smul_eq_mul,hc.1,hc.2,tolerance]
  have hn := ha.1.ne'
  have ho := (sub_pos.mpr ha.2).ne'
  field_simp
  ring

/-- Saturation only matters on feature vectors outside the attainable range. -/
def clip (v : Fin 1 → ℝ) : Mix.Weight :=
  ⟨max 0 (min (v 0) 1), le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩

theorem continuous_clip : Continuous clip :=
  (continuous_const.max ((continuous_apply _).min continuous_const)).subtype_mk _

theorem clip_eq {v : Fin 1 → ℝ} (h : v 0 ∈ Icc (0:ℝ) 1) : (clip v : ℝ) = v 0 :=
  (congrArg (max (0:ℝ)) (min_eq_left h.2)).trans (max_eq_right h.1)

/-- Fit the chance of a joint redraw before choosing a surviving parent. -/
def fit (z : E → ℝ) (hz : Measurable z) : Selector E Mix.Weight :=
  Mix.fit z hz (fun _ : Fin 1 => z) (fun _ => hz) clip continuous_clip

def reference (π : Measure E) (z : E → ℝ) : ℝ → Mix.Weight :=
  Mix.value π z (fun _ : Fin 1 => z) clip

theorem fit_eq (hz : Measurable z) (bz : ∀ x, z x ∈ Icc (0:ℝ) 1)
    {n : ℕ} (k : ℕ) (X : Label n → E) (o : OrderCode n) :
    ((fit z hz).c n k X o : ℝ) = physicalMean z z X o := by
  apply clip_eq
  change physicalMean z z X o ∈ Icc (0:ℝ) 1
  rw [physicalMean]
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun _ _ => (bz _).1) (by positivity)
  · apply (div_le_one (by positivity : 0 < (n:ℝ)+1)).mpr
    exact (Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      (bz (X ((victimRank z X o).succAbove j))).2).trans (by simp)

theorem reference_eq (hz : Measurable z) (hu : π.map z = unitDraw) (hs : 0 ≤ s) :
    (reference π z s : ℝ) = r s / 2 := by
  rw [← rank_mean hz hu hs]
  apply clip_eq
  change cutMean π z z s ∈ Icc (0:ℝ) 1
  rw [rank_mean hz hu hs]
  have h : 0 < r s := Real.exp_pos _
  have h' : r s ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)
  exact ⟨by positivity, by linarith⟩

end ParticleReview.Intrinsic
