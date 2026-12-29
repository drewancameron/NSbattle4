module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The two-rank candidate for a single attempted prior redraw

At a live maximum below a the discount is one. With just one rank
below a the candidate depends on the larger rank. Otherwise it depends
on the smaller rank. Clamping the two arguments outside the unit interval
gives a globally bounded Borel function for the physical kernel. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real
namespace ParticleReview

namespace Redraw

def high (a y : ℝ) := 1 - exp ((y-a)/2) / 2

def density (a x : ℝ) := exp ((x-a)/2) / (1 + max 0 x)

def low (a x : ℝ) := a / (2*(1+a)) - a/4 * ∫ v in a..x, density a v

theorem density_continuous (a : ℝ) : Continuous (density a) := by
  unfold density
  exact (by fun_prop : Continuous (fun x : ℝ => exp ((x-a)/2))).div
    (by fun_prop) (fun x => (add_pos_of_pos_of_nonneg zero_lt_one (le_max_left _ _)).ne')

theorem high_deriv (a x : ℝ) : HasDerivAt (high a) (-exp ((x-a)/2)/4) x := by
  unfold high
  convert! (((((hasDerivAt_id' x).sub_const a).div_const 2).exp).div_const 2).const_sub 1 using 1
  ring

theorem low_deriv (a x : ℝ) : HasDerivAt (low a) (-(a/4) * density a x) x := by
  have hm := density_continuous a
  have h := intervalIntegral.integral_hasDerivAt_right (hm.intervalIntegrable a x)
    hm.aestronglyMeasurable.stronglyMeasurableAtFilter hm.continuousAt
  unfold low
  simpa only [neg_mul] using (h.const_mul (a/4)).const_sub (a / (2*(1+a)))

theorem high_continuous (a : ℝ) : Continuous (high a) :=
  continuous_iff_continuousAt.mpr fun x => (high_deriv a x).continuousAt

theorem low_continuous (a : ℝ) : Continuous (low a) :=
  continuous_iff_continuousAt.mpr fun x => (low_deriv a x).continuousAt

def unitArg (x : ℝ) := max 0 (min x 1)

theorem unitArg_mem (x : ℝ) : unitArg x ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩

theorem unitArg_eq {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : unitArg x = x := by
  rw [unitArg,min_eq_left hx.2,max_eq_right hx.1]

end Redraw
open Redraw

def redrawValue (a x y : ℝ) : ℝ :=
  if max x y < a then 1
  else if min x y < a then high a (unitArg (max x y))
  else low a (unitArg (min x y))

theorem redrawValue_comm (a x y : ℝ) : redrawValue a x y = redrawValue a y x := by
  rw [redrawValue,redrawValue,max_comm x y,min_comm x y]

theorem redrawValue_one {a x y : ℝ} (h : max x y < a) : redrawValue a x y = 1 :=
  ite_eq_left h

theorem redrawValue_sorted {a x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 1) (hay : a ≤ y) :
    redrawValue a x y = if x < a then high a y else low a x := by
  rw [redrawValue,max_eq_right hxy,min_eq_left hxy,ite_eq_right hay.not_gt,
    unitArg_eq ⟨hx.trans hxy,hy⟩,unitArg_eq ⟨hx,hxy.trans hy⟩]

theorem measurable_redrawValue (a : ℝ) :
    Measurable (fun p : ℝ × ℝ => redrawValue a p.1 p.2) := by
  have hu : Measurable unitArg := by unfold unitArg; fun_prop
  exact Measurable.ite (measurableSet_lt (measurable_fst.max measurable_snd) measurable_const)
    measurable_const (Measurable.ite
      (measurableSet_lt (measurable_fst.min measurable_snd) measurable_const)
      ((high_continuous a).measurable.comp (hu.comp (measurable_fst.max measurable_snd)))
      ((low_continuous a).measurable.comp (hu.comp (measurable_fst.min measurable_snd))))

theorem redrawValue_bounded (a : ℝ) : ∃ C : ℝ, ∀ x y, |redrawValue a x y| ≤ C := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (high_continuous a).continuousOn
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (low_continuous a).continuousOn
  refine ⟨max 1 (max B D),fun x y => ?_⟩
  rw [← Real.norm_eq_abs,redrawValue]
  split
  · rw [norm_one]; exact le_max_left _ _
  split
  · exact (hB _ (unitArg_mem _)).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hD _ (unitArg_mem _)).trans ((le_max_right _ _).trans (le_max_right _ _))

end ParticleReview
