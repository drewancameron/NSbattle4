module

public import ParticleSectionPrimitiveUnique
public import ParticleSectionResponseEdge
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # The zero shell value of the backward primitive

The moving-cut primitive has zero shell derivative at every time in the
interval. On the left the rank strip costs quadratically. On the right
the integral is constant, including at the initial radius one.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set Filter Topology
namespace ParticleReview.Growing

variable {X W : Type} [MeasurableSpace X] [MeasurableSpace W]
    {π : Measure X} [IsProbabilityMeasure π]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z f : X → ℝ} {H K s : ℝ} {B : ℝ → X → ℝ}

/-- The shell term in the deterministic response equation vanishes
pointwise in time for the jointly measurable primitive. -/
theorem SectionVolterra.shell (V : SectionVolterra D Q z f B H K)
    (hz : Measurable z) (hu : π.map z = unitDraw) (hs : s ∈ Icc 0 H) :
    HasDerivAt (fun a => ∫ x in {x | z x < a}, sectionPrimitive B H s x ∂π)
      0 (Real.exp (-s)) := by
  let r := Real.exp (-s)
  let F (a : ℝ) := ∫ x in {x | z x < a}, sectionPrimitive B H s x ∂π
  have hr : 0 < r := Real.exp_pos _
  have hr1 : r ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.1)
  have ht : Tendsto (fun a => K * Real.exp H * |a - r|) (𝓝[≠] r) (𝓝 0) := by
    have hi : Tendsto (fun a : ℝ => a) (𝓝[≠] r) (𝓝 r) := nhdsWithin_le_nhds
    simpa using (hi.sub_const r).abs.const_mul (K * Real.exp H)
  change HasDerivAt F 0 r
  refine hasDerivAt_iff_tendsto_slope.mpr (squeeze_zero_norm' ?_ ht)
  filter_upwards [(eventually_gt_nhds hr).filter_mono nhdsWithin_le_nhds] with a ha
  rw [Real.norm_eq_abs,slope_def_field,abs_div]
  rcases lt_or_ge a r with h|h
  · rw [div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr h.ne)),mul_assoc (K * Real.exp H),← sq]
    exact response_edge hz hu V.measurable V.bound V.nonneg V.support hs
      ⟨ha.le,h.le.trans hr1⟩ ⟨hr.le,hr1⟩ le_rfl
  have he : F a = F r := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (measurableSet_lt hz measurable_const) (fun x hx => lt_of_lt_of_le hx h) ?_
    intro x hx
    have hp := sectionPrimitive_edge (a := r) V.bound V.nonneg V.support hs
      (r := r) le_rfl ((min_le_right r r).trans (not_lt.mp hx.2))
    simpa using hp
  rw [he,sub_self,abs_zero,zero_div]
  exact mul_nonneg (mul_nonneg V.nonneg (Real.exp_pos _).le) (abs_nonneg _)

end ParticleReview.Growing
