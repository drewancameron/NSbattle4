module

public import PotentialConvexity
import Mathlib.Analysis.Convex.Measure

/-! # Null potential levels under the smooth prior -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace NestedSampling.Model
variable {d : ℕ}

/-- Every potential level, including the minimum, has zero Lebesgue measure. -/
theorem volume_potential_level (M : Model d) (a : ℝ) : volume {x | M.V x = a} = 0 := by
  have hV := M.strictConvexOn_potential
  let : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr M.dim
  let sublevel := {x | M.V x ≤ a}
  have hconv : Convex ℝ sublevel := by simpa [sublevel] using hV.convexOn.convex_le a
  refine measure_mono_null ?_ (hconv.addHaar_frontier volume)
  intro x (hx : M.V x = a)
  refine ⟨subset_closure (show x ∈ sublevel from hx.le), ?_⟩
  intro hint
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  obtain ⟨w, hw⟩ := exists_norm_eq (Point d) (half_pos hr).le
  have hplus : M.V (x + w) ≤ a := hball (by
    simpa [Metric.mem_ball, dist_eq_norm, hw] using half_lt_self hr)
  have hminus : M.V (x - w) ≤ a := hball (by
    simpa [Metric.mem_ball, dist_eq_norm, sub_eq_add_neg, hw] using half_lt_self hr)
  have hne : x + w ≠ x - w := by
    intro heq
    have hm := midpoint_add_sub ℝ x w
    rw [← heq, midpoint_self] at hm
    have hw0 : w = 0 := by simpa using hm
    rw [hw0, norm_zero] at hw
    linarith
  have hlt := hV.lt_on_openSegment (Set.mem_univ _) (Set.mem_univ _) hne
    (mem_openSegment_add_sub x w)
  exact (hlt.trans_le (max_le hplus hminus)).ne hx

/-- The smooth prior assigns zero mass to every potential level. -/
theorem prior_potential_level (M : Model d) (a : ℝ) : M.prior {x | M.V x = a} = 0 :=
  withDensity_absolutelyContinuous _ _ (M.volume_potential_level a)

/-- Under the prior, the potential has an atomless distribution. -/
theorem noAtoms_potentialLaw (M : Model d) :
    NullSingletonClass (M.prior.map M.V) where
  measure_singleton a := by
    rw [Measure.map_apply M.V_smooth.continuous.measurable (measurableSet_singleton a)]
    exact M.prior_potential_level a

end NestedSampling.Model
