module

public import AngularTrace
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain

/-! # Normal factors of the radial parametrization of interior mass shells -/

@[expose] public section
noncomputable section
open Set Metric MeasureTheory InnerProductSpace Filter
open scoped Topology

namespace NestedSampling.Model
variable {d : ℕ}

/-- Away from the minimum, the mass gradient is the energy gradient multiplied by the
positive derivative of the energy CDF. -/
theorem gradient_mass_eq_smul (M : Model d) {x : Point d} (hx : 0 < M.V x) :
    gradient M.mass x = deriv M.sublevelCDF (M.V x) • gradient M.V x := by
  obtain ⟨m, hm⟩ := M.minimum_zero
  have hc := M.hasDerivAt_sublevelCDF hm hx
  have h : HasFDerivAt M.mass (deriv M.sublevelCDF (M.V x) • fderiv ℝ M.V x) x :=
    hc.deriv ▸ hc.comp_hasFDerivAt x ((M.V_smooth.differentiable (by decide)) x).hasFDerivAt
  simp [gradient, h.fderiv]

/-- The radial slope is the component of the physical potential gradient along the unit ray. -/
theorem energySlope_eq_inner_gradient (M : Model d) (m : Point d) (w : sphere (0 : Point d) 1)
    (v : ℝ) : M.energySlope m w v = inner ℝ (gradient M.V (M.shellPoint m v w)) (w : Point d) :=
  inner_gradient_left.symm

/-- Derivative of the physical shell point in energy at fixed angular coordinate. -/
theorem hasDerivAt_shellPoint_energy (M : Model d) {m : Point d} (hm : M.V m = 0)
    {v : ℝ} (hv : 0 < v) (w : sphere (0 : Point d) 1) :
    HasDerivAt (fun u => M.shellPoint m u w) ((M.energySlope m w v)⁻¹ • (w : Point d)) v :=
  ((M.hasDerivAt_energyRadius hm w hv).smul_const (w : Point d)).const_add m

/-- The radial surface factor from G2.15–G2.16, expressed with the physical normal. -/
def radialSurfaceFactor (M : Model d) (m : Point d) (v : ℝ) (w : sphere (0 : Point d) 1) : ℝ :=
  M.energyRadius m w v ^ (d - 1) * ‖gradient M.V (M.shellPoint m v w)‖ / M.energySlope m w v

/-- On each individual interior shell, the physical coarea weight times the radial surface
factor is exactly the previously normalized angular density. -/
theorem radialSurfaceFactor_mul_coareaWeight (M : Model d) {m : Point d} (hm : M.V m = 0)
    (a : Ioo (0 : ℝ) 1) (w : sphere (0 : Point d) 1) :
    let v : ℝ := M.energyMassIso.symm a
    let x := M.shellPoint m v w
    M.radialSurfaceFactor m v w * (M.p x / ‖gradient M.mass x‖) = M.angularWeight m a w := by
  let v : ℝ := M.energyMassIso.symm a
  let x := M.shellPoint m v w
  have hv : 0 < v := (M.energyMassIso.symm a).2
  have hV : M.V x = v := M.potential_shellPoint hm hv.le w
  have hpos := hV.trans_gt hv
  have hn := norm_ne_zero_iff.mpr (M.gradient_potential_ne_zero hpos)
  change M.energyRadius m w v ^ (d-1) * ‖gradient M.V x‖ / M.energySlope m w v *
    (M.p x / ‖gradient M.mass x‖) =
    (M.energyRadius m w v ^ (d-1) * M.p x / M.energySlope m w v) / deriv M.sublevelCDF v
  rw [M.gradient_mass_eq_smul hpos, hV, norm_smul, Real.norm_eq_abs, abs_of_pos (M.deriv_sublevelCDF_pos hv)]
  field_simp [hn]

/-- At fixed positive energy the angular radius locally extends off the unit sphere to a
differentiable function of the ambient direction. -/
theorem exists_differentiable_radius_extension (M : Model d) {m : Point d} (hm : M.V m = 0)
    {v : ℝ} (hv : 0 < v) (w : sphere (0 : Point d) 1) :
    ∃ ψ : Point d → ℝ, DifferentiableAt ℝ ψ (w : Point d) ∧
      ∀ᶠ (z : sphere (0 : Point d) 1) in 𝓝 w, ψ (z : Point d) = M.energyRadius m z v := by
  let R := M.energyRadius m w v
  let u : Point d × ℝ := (w, R)
  let F := fun z : Point d × ℝ => M.V (m + z.2 • z.1)
  have hF : ContDiff ℝ 3 F := M.V_smooth.comp (by fun_prop)
  have hD := hF.hasStrictFDerivAt (x := u) (by decide)
  have hi : (fderiv ℝ F u ∘L .inr ℝ (Point d) ℝ).IsInvertible := by
    let e := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ (M.energySlope_pos hm w hv).ne')
    refine ⟨e, ?_⟩
    have h1 : HasFDerivAt (fun r : ℝ => F (w,r)) (e : ℝ →L[ℝ] ℝ) R :=
      (M.hasDerivAt_rayPotential m w R).hasFDerivAt_equiv (M.energySlope_pos hm w hv).ne'
    exact h1.unique (hD.hasFDerivAt.comp R (hasFDerivAt_prodMk_right (w : Point d) R))
  refine ⟨hD.implicitFunctionOfProdDomain hi,
    (hD.hasStrictFDerivAt_implicitFunctionOfProdDomain hi).hasFDerivAt.differentiableAt, ?_⟩
  have hR : Continuous (fun z : sphere (0 : Point d) 1 => M.energyRadius m z v) :=
    (M.continuous_energyRadius hm).comp (f := fun z : sphere (0 : Point d) 1 => (v,z))
      (continuous_const.prodMk continuous_id)
  have hpair : Tendsto (fun z : sphere (0 : Point d) 1 => ((z : Point d), M.energyRadius m z v))
      (𝓝 w) (𝓝 u) := (continuous_subtype_val.prodMk hR).continuousAt
  filter_upwards [hpair.eventually (hD.eventually_apply_eq_iff_implicitFunctionOfProdDomain hi)] with z hz
  exact hz.mp ((M.rayPotential_energyRadius hm z hv.le).trans (M.rayPotential_energyRadius hm w hv.le).symm)

/-- Angular derivative of the level radius along a differentiable sphere-valued curve;
the quotient is the tangential implicit derivative in G2.16. -/
theorem hasDerivAt_energyRadius_along_direction (M : Model d) {m : Point d} (hm : M.V m = 0)
    {v : ℝ} (hv : 0 < v) {c : ℝ → sphere (0 : Point d) 1} {t : ℝ} {e : Point d}
    (hc : HasDerivAt (fun s => (c s : Point d)) e t) :
    HasDerivAt (fun s => M.energyRadius m (c s) v)
      (-(M.energyRadius m (c t) v * inner ℝ (gradient M.V (M.shellPoint m v (c t))) e) /
        M.energySlope m (c t) v) t := by
  let R := fun s => M.energyRadius m (c s) v
  have hcc : ContinuousAt c t := (Topology.IsInducing.subtypeVal.continuousAt_iff).mpr hc.continuousAt
  obtain ⟨ψ,hψ,hlocal⟩ := M.exists_differentiable_radius_extension hm hv (c t)
  have hψR : (fun s => ψ (c s : Point d)) =ᶠ[𝓝 t] R := hcc.eventually hlocal
  have hR : DifferentiableAt ℝ R t :=
    (hψ.comp t hc.differentiableAt).congr_of_eventuallyEq hψR.symm
  have hX := (hR.hasDerivAt.smul hc).const_add m
  have hV := (M.V_smooth.differentiable (by decide) (M.shellPoint m v (c t))).hasFDerivAt.comp_hasDerivAt t hX
  have hconst : (fun s => M.V (m + R s • (c s : Point d))) = fun _ => v :=
    funext fun s => M.potential_shellPoint hm hv.le (c s)
  change HasDerivAt (fun s => M.V (m + R s • (c s : Point d))) _ t at hV
  rw [hconst] at hV
  have heq := hV.unique (hasDerivAt_const t v)
  have hz : deriv R t = -(R t * inner ℝ (gradient M.V (M.shellPoint m v (c t))) e) /
      M.energySlope m (c t) v := by
    apply (eq_div_iff (M.energySlope_pos hm (c t) hv).ne').mpr
    rw [inner_gradient_left]
    have hzero : R t * fderiv ℝ M.V (M.shellPoint m v (c t)) e +
        deriv R t * M.energySlope m (c t) v = 0 := by
      simpa only [map_add, map_smul, smul_eq_mul, shellPoint, energySlope] using heq
    linarith only [hzero]
  exact hz ▸ hR.hasDerivAt

/-- Physical tangent vector of the shell along any differentiable curve of directions. -/
theorem hasDerivAt_shellPoint_along_direction (M : Model d) {m : Point d} (hm : M.V m = 0)
    {v : ℝ} (hv : 0 < v) {c : ℝ → sphere (0 : Point d) 1} {t : ℝ} {e : Point d}
    (hc : HasDerivAt (fun s => (c s : Point d)) e t) :
    HasDerivAt (fun s => M.shellPoint m v (c s))
      (M.energyRadius m (c t) v • e +
        (-(M.energyRadius m (c t) v * inner ℝ (gradient M.V (M.shellPoint m v (c t))) e) /
          M.energySlope m (c t) v) • (c t : Point d)) t :=
  (((M.hasDerivAt_energyRadius_along_direction hm hv hc).smul hc).const_add m)

/-- The norm ratio in the surface factor is the square-root correction from the tangential
component of the potential gradient in G2.16. -/
theorem radial_normal_correction (M : Model d) {m : Point d} (hm : M.V m = 0)
    {v : ℝ} (hv : 0 < v) (w : sphere (0 : Point d) 1) :
    let g := gradient M.V (M.shellPoint m v w)
    let b := M.energySlope m w v
    Real.sqrt (1 + ‖g - b • (w : Point d)‖ ^ 2 / b ^ 2) = ‖g‖ / b := by
  let g := gradient M.V (M.shellPoint m v w)
  let b := M.energySlope m w v
  have hb : 0 < b := M.energySlope_pos hm w hv
  have hgw : inner ℝ g (w : Point d) = b := (M.energySlope_eq_inner_gradient m w v).symm
  have ht : ‖g - b • (w : Point d)‖ ^ 2 = ‖g‖ ^ 2 - b ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, hgw, norm_smul, Real.norm_eq_abs, abs_of_pos hb,
      norm_eq_of_mem_sphere w]
    ring
  change Real.sqrt (1 + ‖g - b • (w : Point d)‖ ^ 2 / b ^ 2) = ‖g‖ / b
  rw [ht, ← Real.sqrt_sq (div_nonneg (norm_nonneg g) hb.le)]
  congr 1
  field_simp [hb.ne']
  ring

/-- Unit normalization makes the physical shell integral absolutely convergent
for every bounded Borel test on this same level. -/
theorem integrableOn_shell_of_tau_unit (M : Model d) {a : ℝ}
    (hunit : tau M a (fun _ => 1) = 1) {f : Point d → ℝ}
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    IntegrableOn (fun x => f x * (M.p x / ‖gradient M.mass x‖)) {x | M.mass x = a}
      (Measure.euclideanHausdorffMeasure (d-1)) := by
  let μ := (Measure.euclideanHausdorffMeasure (d-1)).restrict {x : Point d | M.mass x = a}
  have hw : (∫ x, M.p x / ‖gradient M.mass x‖ ∂μ) = 1 := by simpa [tau, μ] using hunit
  exact (integrable_of_integral_eq_one hw).bdd_mul hf.aestronglyMeasurable (ae_of_all μ hb)

end NestedSampling.Model
