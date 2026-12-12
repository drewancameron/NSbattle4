module

public import SurfaceJacobian

/-! # Hausdorff area of the radial chart and the physical boundary integral -/

@[expose] public section
noncomputable section
open Set Metric MeasureTheory InnerProductSpace

namespace NestedSampling.Model
variable {d : ℕ}

/-- Each positive energy shell has a single radial chart with no multiplicities. -/
theorem isClosedEmbedding_shellPoint (M : Model d) {m : Point d} (hm : M.V m = 0)
    {v : ℝ} (hv : 0 < v) : Topology.IsClosedEmbedding (M.shellPoint m v) := by
  have hP : Continuous (M.shellPoint m v) :=
    (M.continuous_shellPoint hm).comp (f := fun w : sphere (0 : Point d) 1 => (v, w))
      (continuous_const.prodMk continuous_id)
  apply hP.isClosedEmbedding
  intro w u heq
  have h := add_left_cancel (show m + M.energyRadius m w v • (w : Point d) =
      m + M.energyRadius m u v • (u : Point d) from heq)
  have hr := congrArg norm h
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (M.energyRadius_pos hm _ hv),
    norm_eq_of_mem_sphere, mul_one] at hr
  rw [← hr] at h
  exact Subtype.ext ((smul_right_injective _ (M.energyRadius_pos hm w hv).ne') h)

/-- The surface area density is a continuous function of direction at each positive energy. -/
theorem continuous_radialSurfaceFactor (M : Model d) {m : Point d} (hm : M.V m = 0)
    {v : ℝ} (hv : 0 < v) : Continuous (M.radialSurfaceFactor m v) := by
  have pair : Continuous (fun w : sphere (0 : Point d) 1 => (v, w)) :=
    continuous_const.prodMk continuous_id
  have hgrad : Continuous (gradient M.V) :=
    (toDual ℝ (Point d)).symm.continuous.comp (M.V_smooth.fderiv_right (m := 1) (by decide)).continuous
  have hR : Continuous (fun w => M.energyRadius m w v) := (M.continuous_energyRadius hm).comp (f := fun w : sphere (0 : Point d) 1 => (v, w)) pair
  have hP : Continuous (M.shellPoint m v) := (M.continuous_shellPoint hm).comp (f := fun w : sphere (0 : Point d) 1 => (v, w)) pair
  have hS : Continuous (fun w => M.energySlope m w v) := (M.continuous_energySlope hm).comp (f := fun w : sphere (0 : Point d) 1 => (v, w)) pair
  exact ((hR.pow (d - 1)).mul (hgrad.comp hP).norm).div hS (fun w => (M.energySlope_pos hm w hv).ne')

/-- A Borel-set area formula for the unweighted chart suffices for the physical boundary
integral at this particular mass. The tests may take either sign. -/
theorem tau_eq_massAngularTrace_of_chart_area (M : Model d) {m : Point d} (hm : M.V m = 0)
    (a : Ioo (0 : ℝ) 1)
    (harea : ∀ s : Set (sphere (0 : Point d) 1), MeasurableSet s →
      Measure.euclideanHausdorffMeasure (d - 1) (M.shellPoint m (M.energyMassIso.symm a) '' s) =
        ∫⁻ w in s, ENNReal.ofReal (M.radialSurfaceFactor m (M.energyMassIso.symm a) w)
          ∂(volume : Measure (Point d)).toSphere)
    (f : Point d → ℝ) : tau M a f = M.massAngularTrace m a f := by
  let v : ℝ := M.energyMassIso.symm a
  let P := M.shellPoint m v
  let J := M.radialSurfaceFactor m v
  let σ := (volume : Measure (Point d)).toSphere
  have hv : 0 < v := (M.energyMassIso.symm a).2
  have hP := M.isClosedEmbedding_shellPoint hm hv
  have hJ : Measurable (fun w => ENNReal.ofReal (J w)) :=
    (M.continuous_radialSurfaceFactor hm hv).measurable.ennreal_ofReal
  have hJ₀ (w) : 0 ≤ J w := div_nonneg
    (mul_nonneg (pow_nonneg (M.energyRadius_nonneg m w v) _) (norm_nonneg _))
    (M.energySlope_pos hm w hv).le
  have hμ : (Measure.euclideanHausdorffMeasure (d - 1)).restrict {x | M.mass x = a} =
      (σ.withDensity (fun w => ENNReal.ofReal (J w))).map P := by
    ext s hs
    rw [Measure.restrict_apply hs, Measure.map_apply hP.continuous.measurable hs,
      withDensity_apply _ (hP.continuous.measurable hs), ← M.range_massShellPoint hm a,
      ← image_preimage_eq_inter_range]
    exact harea _ (hP.continuous.measurable hs)
  rw [tau, hμ, hP.integral_map, integral_withDensity_eq_integral_toReal_smul hJ
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul, massAngularTrace, angularTrace, ← integral_div]
  apply integral_congr_ae
  apply ae_of_all
  intro w
  dsimp only
  rw [ENNReal.toReal_ofReal (hJ₀ w)]
  change J w * (f (P w) * (M.p (P w) / ‖gradient M.mass (P w)‖)) =
    M.radialPriorDensity m w v * f (P w) / deriv M.sublevelCDF v
  calc
    _ = (J w * (M.p (P w) / ‖gradient M.mass (P w)‖)) * f (P w) := by ring
    _ = M.angularWeight m a w * f (P w) := by rw [M.radialSurfaceFactor_mul_coareaWeight hm a w]
    _ = _ := by change (M.radialPriorDensity m w v / _) * _ = _; ring

end NestedSampling.Model
