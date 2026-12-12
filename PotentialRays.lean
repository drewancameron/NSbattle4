module

public import PriorMass
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Quantitative growth away from a minimum of the potential -/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology

namespace NestedSampling.Model
variable {d : ℕ}

/-- A positive uniform lower bound on the Hessian, selected from the model hypothesis. -/
def hessianLowerBound (M : Model d) : ℝ := M.hessian.choose

theorem hessianLowerBound_pos (M : Model d) : 0 < M.hessianLowerBound :=
  M.hessian.choose_spec.1

/-- Energy on the line through `m` in direction `w`, with signed radius `r`. -/
def rayPotential (M : Model d) (m w : Point d) (r : ℝ) : ℝ := M.V (m + r • w)

theorem hasDerivAt_rayPotential (M : Model d) (m w : Point d) (r : ℝ) :
    HasDerivAt (M.rayPotential m w) (fderiv ℝ M.V (m + r • w) w) r := by
  have hline : HasDerivAt (fun s : ℝ => m + s • w) w r := by
    simpa using ((hasDerivAt_id' r).smul_const w).const_add m
  exact ((M.V_smooth.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt r hline)

private theorem hasDerivAt_raySlope (M : Model d) (m w : Point d) (r : ℝ) :
    HasDerivAt (fun s : ℝ => fderiv ℝ M.V (m + s • w) w)
      ((fderiv ℝ (fderiv ℝ M.V) (m + r • w) w) w) r := by
  have hline : HasDerivAt (fun s : ℝ => m + s • w) w r := by
    simpa using ((hasDerivAt_id' r).smul_const w).const_add m
  have hDV := (M.V_smooth.fderiv_right (m := 1) (by decide)).differentiable (by decide)
  simpa [Function.comp_def] using ((hDV _).hasFDerivAt.comp_hasDerivAt r hline).clm_apply
    (hasDerivAt_const r w)

theorem fderiv_potential_eq_zero_at_min (M : Model d) {m : Point d} (hm : M.V m = 0) :
    fderiv ℝ M.V m = 0 :=
  (show IsLocalMin M.V m from Eventually.of_forall fun x => hm ▸ M.V_nonneg x).fderiv_eq_zero

/-- The radial derivative grows at least linearly in radius for any direction. -/
theorem radialSlope_lowerBound (M : Model d) {m : Point d} (hm : M.V m = 0)
    (w : Point d) {r : ℝ} (hr : 0 ≤ r) :
    M.hessianLowerBound * ‖w‖ ^ 2 * r ≤ fderiv ℝ M.V (m + r • w) w := by
  have hb := mul_sub_le_image_sub_of_le_deriv
    (fun s => (M.hasDerivAt_raySlope m w s).differentiableAt)
    (fun s => (M.hasDerivAt_raySlope m w s).deriv ▸ M.hessian.choose_spec.2 (m + s • w) w) hr
  simpa [hessianLowerBound, M.fderiv_potential_eq_zero_at_min hm] using hb

/-- On a unit ray the derivative at radius r is at least c r (G2.4). -/
theorem deriv_rayPotential_lowerBound (M : Model d) {m : Point d} (hm : M.V m = 0)
    {w : Point d} (hw : ‖w‖ = 1) {r : ℝ} (hr : 0 ≤ r) :
    M.hessianLowerBound * r ≤ deriv (M.rayPotential m w) r := by
  rw [(M.hasDerivAt_rayPotential m w r).deriv]
  simpa [hw] using M.radialSlope_lowerBound hm w hr

/-- Segment integration gives a quadratic lower bound using the same Hessian constant (G2.3). -/
theorem potential_quadratic_lowerBound (M : Model d) {m : Point d} (hm : M.V m = 0)
    (x : Point d) : M.hessianLowerBound / 2 * ‖x - m‖ ^ 2 ≤ M.V x := by
  let w := x - m
  let A := M.hessianLowerBound * ‖w‖ ^ 2 / 2
  let g := fun t : ℝ => M.rayPotential m w t - A * t ^ 2
  have hg (t : ℝ) : HasDerivAt g (fderiv ℝ M.V (m + t • w) w - A * (2 * t)) t := by
    simpa [g, Pi.sub_def] using (M.hasDerivAt_rayPotential m w t).sub (((hasDerivAt_id' t).pow 2).const_mul A)
  have hmono : MonotoneOn g (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      ((continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt).continuousOn)
      (fun t _ => (hg t).hasDerivWithinAt)
    intro t ht
    have h := M.radialSlope_lowerBound hm w (interior_subset ht)
    dsimp [A]
    linarith
  have h := hmono (show (0 : ℝ) ∈ Ici 0 from le_rfl) (show (1 : ℝ) ∈ Ici 0 by norm_num) zero_le_one
  simp [g, A, rayPotential, w, hm, add_comm m] at h
  linarith

theorem potential_eq_zero_iff_eq_min (M : Model d) {m : Point d} (hm : M.V m = 0)
    (x : Point d) : M.V x = 0 ↔ x = m := by
  refine ⟨fun hx => ?_, fun h => h ▸ hm⟩
  by_contra hne
  have hpos := mul_pos (half_pos M.hessianLowerBound_pos)
    (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
  exact (hpos.trans_le (M.potential_quadratic_lowerBound hm x)).ne' hx

/-- The potential gradient is nonzero at each positive energy. -/
theorem gradient_potential_ne_zero (M : Model d) {x : Point d} (hx : 0 < M.V x) :
    gradient M.V x ≠ 0 := by
  obtain ⟨m, hm⟩ := M.minimum_zero
  have hxm : x ≠ m := fun h => hx.ne' (h ▸ hm)
  have hb := M.radialSlope_lowerBound hm (x - m) zero_le_one
  simp [add_comm m] at hb
  have hpos := mul_pos M.hessianLowerBound_pos (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxm)))
  intro hzero
  rw [← toDual_gradient, hzero] at hb
  exact hpos.not_ge (by simpa using hb)

/-- The potential tends to infinity whenever its argument escapes compact subsets. -/
theorem tendsto_potential_cocompact (M : Model d) : Tendsto M.V (cocompact (Point d)) atTop := by
  obtain ⟨m, hm⟩ := M.minimum_zero
  apply tendsto_atTop_mono (M.potential_quadratic_lowerBound hm)
  have hnorm : Tendsto (fun x => ‖x - m‖) (cocompact (Point d)) atTop := by
    simpa [dist_eq_norm] using tendsto_dist_right_cocompact_atTop m
  exact ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hnorm).const_mul_atTop (half_pos M.hessianLowerBound_pos)

theorem strictMonoOn_rayPotential (M : Model d) {m w : Point d} (hm : M.V m = 0)
    (hw : ‖w‖ = 1) : StrictMonoOn (M.rayPotential m w) (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
    ((continuous_iff_continuousAt.mpr fun r => (M.hasDerivAt_rayPotential m w r).continuousAt).continuousOn)
  intro r hr
  rw [interior_Ici] at hr
  exact (mul_pos M.hessianLowerBound_pos hr).trans_le (M.deriv_rayPotential_lowerBound hm hw hr.le)

theorem tendsto_rayPotential_atTop (M : Model d) {m w : Point d} (hm : M.V m = 0)
    (hw : ‖w‖ = 1) : Tendsto (M.rayPotential m w) atTop atTop := by
  apply tendsto_atTop_mono (f := fun r : ℝ => M.hessianLowerBound / 2 * r ^ 2)
  · intro r
    simpa [rayPotential, norm_smul, hw, Real.norm_eq_abs] using
      M.potential_quadratic_lowerBound hm (m + r • w)
  · exact Tendsto.const_mul_atTop (half_pos M.hessianLowerBound_pos) (tendsto_pow_atTop (by decide))

/-- Every nonnegative energy is attained at exactly one nonnegative radius on each unit ray. -/
theorem existsUnique_rayPotential_eq (M : Model d) {m w : Point d} (hm : M.V m = 0)
    (hw : ‖w‖ = 1) {v : ℝ} (hv : 0 ≤ v) : ∃! r : ℝ, 0 ≤ r ∧ M.rayPotential m w r = v := by
  obtain ⟨R, hR, hvR⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((M.tendsto_rayPotential_atTop hm hw).eventually_ge_atTop v)).exists
  have hcont := (continuous_iff_continuousAt.mpr fun r => (M.hasDerivAt_rayPotential m w r).continuousAt)
  obtain ⟨r, hr, hval⟩ := intermediate_value_Icc hR hcont.continuousOn
    (show v ∈ Icc (M.rayPotential m w 0) (M.rayPotential m w R) from
      ⟨by simpa [rayPotential, hm] using hv, hvR⟩)
  exact ⟨r, ⟨hr.1, hval⟩, fun s hs => ((M.strictMonoOn_rayPotential hm hw).eq_iff_eq hs.1 hr.1).mp
    (hs.2.trans hval.symm)⟩

end NestedSampling.Model
