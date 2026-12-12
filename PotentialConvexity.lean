module

public import MassGeometry
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Convex.Deriv

/-! # Strict convexity of the smooth model potential -/

@[expose] public section

noncomputable section

namespace NestedSampling.Model
variable {d : ℕ}

/-- The Hessian lower bound makes the restriction to each nonconstant line strictly convex. -/
theorem strictConvexOn_potential (M : Model d) : StrictConvexOn ℝ Set.univ M.V := by
  obtain ⟨c, hc, hess⟩ := M.hessian
  have hV := M.V_smooth.differentiable (by decide)
  have hDV := (M.V_smooth.fderiv_right (m := 1) (by decide)).differentiable (by decide)
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hxy a b ha hb hab
  let line := AffineMap.lineMap (k := ℝ) x y
  let w := y - x
  have hline (t : ℝ) : HasDerivAt line w t := AffineMap.hasDerivAt_lineMap
  have hfirst : deriv (M.V ∘ line) = fun t => fderiv ℝ M.V (line t) w :=
    funext fun t => ((hV (line t)).hasFDerivAt.comp_hasDerivAt t (hline t)).deriv
  have hcurve : StrictConvexOn ℝ Set.univ (M.V ∘ line) := by
    apply strictConvexOn_univ_of_deriv2_pos
      (M.V_smooth.continuous.comp (continuous_iff_continuousAt.mpr fun t => (hline t).continuousAt))
    intro t
    change 0 < deriv (deriv (M.V ∘ line)) t
    rw [hfirst]
    have hsecond : HasDerivAt (fun s => fderiv ℝ M.V (line s) w)
        ((fderiv ℝ (fderiv ℝ M.V) (line t) w) w) t := by
      simpa [Function.comp_def] using
        ((hDV (line t)).hasFDerivAt.comp_hasDerivAt t (hline t)).clm_apply (hasDerivAt_const t w)
    rw [hsecond.deriv]
    exact (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)))).trans_le
      (hess (line t) w)
  have h := hcurve.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ 1) zero_ne_one ha hb hab
  simpa [Function.comp_def, line, AffineMap.lineMap_apply_module, show 1 - b = a by linarith] using h

/-- Every attained potential value admits a strictly higher attained value. -/
theorem exists_potential_gt (M : Model d) (x : Point d) : ∃ y, M.V x < M.V y := by
  have : Nonempty (Fin d) := ⟨⟨0, lt_of_lt_of_le (by decide : 0 < 2) M.dim⟩⟩
  obtain ⟨y, hy⟩ := exists_ne x
  let z := Equiv.pointReflection x y
  have hmid : midpoint ℝ y z = x := midpoint_pointReflection_right _ _
  have hyz : y ≠ z := fun heq => hy (by simpa [← heq] using hmid)
  have hlt := M.strictConvexOn_potential.lt_on_openSegment (Set.mem_univ y) (Set.mem_univ z) hyz
    (midpoint_mem_openSegment (𝕜 := ℝ) y z)
  rw [hmid, lt_max_iff] at hlt
  exact hlt.elim (fun h => ⟨y, h⟩) (fun h => ⟨z, h⟩)

end NestedSampling.Model
