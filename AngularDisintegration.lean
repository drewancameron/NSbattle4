module

public import AngularTrace
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # Disintegration of the prior by the normalized angular kernel -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal

namespace NestedSampling.Model
variable {d : ℕ}

private theorem lintegral_polar [Nontrivial (Point d)] {f : Point d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x = ∫⁻ w : sphere (0 : Point d) 1, ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (d-1)) * f (r • w.val) ∂volume ∂(volume : Measure (Point d)).toSphere := by
  let E := Point d
  let μ : Measure E := volume
  let e := homeomorphUnitSphereProd E
  let g := fun u : sphere (0 : E) 1 × Ioi (0 : ℝ) => f (u.2.val • u.1.val)
  have hg : Measurable g := hf.comp (by fun_prop)
  have he (x : ({0}ᶜ : Set E)) : g (e x) = f x.val :=
    congrArg f (congrArg Subtype.val (e.symm_apply_apply x))
  calc
    _ = ∫⁻ x : ({0}ᶜ : Set E), f x.val ∂μ.comap (↑) := by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
    _ = ∫⁻ z, g z ∂μ.toSphere.prod (.volumeIoiPow (Module.finrank ℝ E - 1)) := by
      simpa only [← he] using μ.measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb e.measurableEmbedding g
    _ = _ := by
      rw [lintegral_prod _ hg.aemeasurable]
      apply lintegral_congr
      intro w
      have hgw : Measurable (fun r : Ioi (0 : ℝ) => f (r.val • w.val)) := hf.comp (by fun_prop)
      simp only [E, Point, finrank_euclideanSpace_fin, Measure.volumeIoiPow, g]
      rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_subtype_coe.pow_const _).ennreal_ofReal hgw]
      exact lintegral_subtype_comap (measurableSet_Ioi (a := (0 : ℝ)))
        (fun r : ℝ => ENNReal.ofReal (r ^ (d-1)) * f (r • w.val))

/-- On each ray, the energy derivative of its inverse radius converts the physical polar
volume density to the energy density used in the angular kernel. -/
theorem lintegral_ray_eq_energy (M : Model d) {m : Point d} (hm : M.V m = 0)
    (w : sphere (0 : Point d) 1) (f : Point d → ℝ≥0∞) :
    (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d-1)) *
      (ENNReal.ofReal (M.p (m + r • (w : Point d))) * f (m + r • (w : Point d)))) =
    ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (M.radialPriorDensity m w v) * f (M.shellPoint m v w) := by
  let R := M.energyRadius m w
  have hinj : InjOn R (Ioi (0 : ℝ)) := fun x hx y hy h => by
    rw [← M.rayPotential_energyRadius hm w hx.le, ← M.rayPotential_energyRadius hm w hy.le]
    exact congrArg (M.rayPotential m w) h
  have hrange : R '' Ioi (0 : ℝ) = Ioi 0 := by
    apply subset_antisymm
    · rintro _ ⟨v,hv,rfl⟩
      exact M.energyRadius_pos hm w hv
    · intro r hr
      refine ⟨M.rayPotential m w r, ?_, M.energyRadius_rayPotential hm w hr.le⟩
      have h := M.strictMonoOn_rayPotential hm (norm_eq_of_mem_sphere w) (show (0:ℝ) ∈ Ici 0 from le_rfl) hr.le hr
      simpa [rayPotential, hm] using h
  let g := fun r : ℝ => ENNReal.ofReal (r ^ (d-1)) *
    (ENNReal.ofReal (M.p (m + r • (w : Point d))) * f (m + r • (w : Point d)))
  have hsub := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun v hv => (M.hasDerivAt_energyRadius hm w hv).hasDerivWithinAt) hinj g
  rw [hrange] at hsub
  refine hsub.trans ?_
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro v hv
  have hR := pow_nonneg (M.energyRadius_nonneg m w v) (d-1)
  have hS := M.energySlope_pos hm w hv
  simp only [g, abs_of_pos (inv_pos.mpr hS), radialPriorDensity, shellPoint, div_eq_mul_inv,
    ENNReal.ofReal_mul (mul_nonneg hR (M.p_pos _).le), ENNReal.ofReal_mul hR]
  ac_rfl

/-- Changing energy to interior prior mass cancels the CDF derivative in the normalized weight. -/
theorem lintegral_energy_eq_mass (M : Model d) {m : Point d} (hm : M.V m = 0)
    (w : sphere (0 : Point d) 1) (f : Point d → ℝ≥0∞) :
    (∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (M.radialPriorDensity m w v) * f (M.shellPoint m v w)) =
    ∫⁻ a : Ioo (0 : ℝ) 1, ENNReal.ofReal (M.angularWeight m a w) *
      f (M.shellPoint m (M.energyMassIso.symm a) w) ∂(volume.comap Subtype.val) := by
  classical
  let g := fun a : ℝ => if h : a ∈ Ioo (0 : ℝ) 1 then
    ENNReal.ofReal (M.angularWeight m ⟨a,h⟩ w) * f (M.shellPoint m (M.energyMassIso.symm ⟨a,h⟩) w) else 0
  have himage : M.sublevelCDF '' Ioi 0 = Ioo 0 1 := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨v,hv,rfl⟩
      exact M.sublevelCDF_mem_Ioo hv
    · intro a ha
      let v := M.energyMassIso.symm ⟨a,ha⟩
      refine ⟨v, v.2, ?_⟩
      exact (M.energyMassIso_apply v).symm.trans (congrArg Subtype.val (M.energyMassIso.apply_symm_apply _))
  have hsub := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun v hv => (M.hasDerivAt_sublevelCDF hm hv).hasDerivWithinAt)
    (M.strictMonoOn_sublevelCDF.mono Ioi_subset_Ici_self).injOn g
  rw [himage] at hsub
  calc
    _ = ∫⁻ a in Ioo (0 : ℝ) 1, g a := by
      rw [hsub]
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro v hv
      let e : Ioi (0 : ℝ) := ⟨v,hv⟩
      have ha : (M.energyMassIso e : ℝ) = M.sublevelCDF v := M.energyMassIso_apply e
      dsimp only
      rw [← ha, show g (M.energyMassIso e) = ENNReal.ofReal (M.angularWeight m (M.energyMassIso e) w) *
          f (M.shellPoint m (M.energyMassIso.symm (M.energyMassIso e)) w) by exact dite_eq_left (M.energyMassIso e).2]
      rw [angularWeight, M.energyMassIso.symm_apply_apply, ← (M.hasDerivAt_sublevelCDF hm hv).deriv,
        abs_of_pos (M.deriv_sublevelCDF_pos hv), ← mul_assoc, ← ENNReal.ofReal_mul (M.deriv_sublevelCDF_pos hv).le]
      congr 2
      change M.radialPriorDensity m w v = deriv M.sublevelCDF v * (M.radialPriorDensity m w v / deriv M.sublevelCDF v)
      field_simp [(M.deriv_sublevelCDF_pos hv).ne']
    _ = _ := by
      rw [← lintegral_subtype_comap measurableSet_Ioo g]
      exact lintegral_congr fun a => dite_eq_left a.2

/-- Integrating an arbitrary nonnegative Borel test against the angular probability kernel
over the open unit mass interval recovers its integral under the physical prior. -/
theorem lintegral_prior_eq_massAngularKernel (M : Model d) {m : Point d} (hm : M.V m = 0)
    {f : Point d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂M.prior = ∫⁻ a : Ioo (0 : ℝ) 1, ∫⁻ x, f x ∂M.massAngularKernel hm a
      ∂(volume.comap Subtype.val) := by
  let : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr M.dim
  let μ : Measure (Ioo (0 : ℝ) 1) := volume.comap Subtype.val
  have : IsFiniteMeasure μ := by
    constructor
    change volume.comap Subtype.val univ < ∞
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Ioo).comap_apply, image_univ, Subtype.range_coe]
    simp
  let σ := (volume : Measure (Point d)).toSphere
  let g := fun x : Point d => ENNReal.ofReal (M.p x) * f x
  have hg : Measurable g := M.p_smooth.continuous.measurable.ennreal_ofReal.mul hf
  let h := fun (a : Ioo (0 : ℝ) 1) (w : sphere (0 : Point d) 1) =>
    ENNReal.ofReal (M.angularWeight m a w) * f (M.shellPoint m (M.energyMassIso.symm a) w)
  have hh : Measurable (Function.uncurry h) :=
    (M.continuous_angularWeight hm).measurable.ennreal_ofReal.mul (hf.comp (M.continuous_massShellPoint hm).measurable)
  calc
    ∫⁻ x, f x ∂M.prior = ∫⁻ x, g x := lintegral_withDensity_eq_lintegral_mul _
      M.p_smooth.continuous.measurable.ennreal_ofReal hf
    _ = ∫⁻ x, g (m + x) := ((measurePreserving_add_left volume m).lintegral_comp hg).symm
    _ = ∫⁻ w, ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d-1)) * g (m + r • w.val) ∂volume ∂σ :=
      lintegral_polar (hg.comp (measurable_const_add m))
    _ = ∫⁻ w, ∫⁻ a, h a w ∂μ ∂σ := lintegral_congr fun w =>
      (M.lintegral_ray_eq_energy hm w f).trans (M.lintegral_energy_eq_mass hm w f)
    _ = ∫⁻ a, ∫⁻ w, h a w ∂σ ∂μ := (lintegral_lintegral_swap hh.aemeasurable).symm
    _ = _ := by
      apply lintegral_congr
      intro a
      have hP : Measurable (M.shellPoint m (M.energyMassIso.symm a)) :=
        (M.continuous_massShellPoint hm).measurable.comp
          (f := fun w : sphere (0 : Point d) 1 => (a, w)) measurable_prodMk_left
      have hW : Measurable (M.angularWeight m a) :=
        (M.continuous_angularWeight hm).measurable.comp
          (f := fun w : sphere (0 : Point d) 1 => (a, w)) measurable_prodMk_left
      change _ = ∫⁻ x, f x ∂Measure.map _ _
      rw [lintegral_map hf hP]
      exact (lintegral_withDensity_eq_lintegral_mul σ hW.ennreal_ofReal (hf.comp hP)).symm

/-- The prior is the uniform mixture of the physical angular shell measures. -/
theorem prior_eq_bind_massAngularKernel (M : Model d) {m : Point d} (hm : M.V m = 0) :
    M.prior = ((volume : Measure ℝ).comap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ)).bind
      (M.massAngularKernel hm) := by
  ext s hs
  rw [Measure.bind_apply hs (M.massAngularKernel hm).measurable.aemeasurable,
    ← lintegral_indicator_one hs, M.lintegral_prior_eq_massAngularKernel hm (measurable_one.indicator hs)]
  simp_rw [lintegral_indicator_one hs]

/-- Real integrable Borel tests disintegrate into their normalized angular traces. -/
theorem integral_prior_eq_massAngularTrace (M : Model d) {m : Point d} (hm : M.V m = 0)
    {f : Point d → ℝ} (hf : Measurable f) (hi : Integrable f M.prior) :
    ∫ x, f x ∂M.prior = ∫ a : Ioo (0 : ℝ) 1, M.massAngularTrace m a f ∂(volume.comap Subtype.val) := by
  let μ : Measure (Ioo (0 : ℝ) 1) := volume.comap Subtype.val
  let κ := M.massAngularKernel hm
  have hmix : M.prior = (κ ∘ₖ Kernel.const Unit μ) () :=
    (M.prior_eq_bind_massAngularKernel hm).trans (Measure.comp_eq_comp_const_apply (κ := κ) (μ := μ))
  rw [hmix] at hi ⊢
  rw [Kernel.integral_comp hi]
  exact integral_congr_ae (ae_of_all _ fun a => M.integral_massAngularKernel hm a hf)

/-- The same disintegration holds after restriction to any Borel set of masses. -/
theorem setIntegral_prior_eq_massAngularTrace (M : Model d) {m : Point d} (hm : M.V m = 0)
    {s : Set ℝ} (hs : MeasurableSet s) {f : Point d → ℝ} (hf : Measurable f)
    (hi : IntegrableOn f (M.mass ⁻¹' s) M.prior) :
    ∫ x in M.mass ⁻¹' s, f x ∂M.prior =
      ∫ a in (Subtype.val ⁻¹' s : Set (Ioo (0 : ℝ) 1)), M.massAngularTrace m a f
        ∂(volume.comap Subtype.val) := by
  classical
  rw [← integral_indicator (M.measurable_mass hs),
    M.integral_prior_eq_massAngularTrace hm (hf.indicator (M.measurable_mass hs))
      ((integrable_indicator_iff (M.measurable_mass hs)).mpr hi),
    ← integral_indicator (measurable_subtype_coe hs)]
  apply integral_congr_ae
  filter_upwards with a
  by_cases ha : a ∈ (Subtype.val ⁻¹' s : Set (Ioo (0 : ℝ) 1))
  · rw [indicator_of_mem ha]
    exact M.massAngularTrace_congr hm a fun x hx =>
      indicator_of_mem (show x ∈ M.mass ⁻¹' s from by change M.mass x ∈ s; rw [show M.mass x = a from hx]; exact ha) _
  · rw [indicator_of_notMem ha]
    have h := M.massAngularTrace_congr hm a (f := (M.mass ⁻¹' s).indicator f) (g := fun _ => 0)
      (fun x hx => indicator_of_notMem (show x ∉ M.mass ⁻¹' s from by change M.mass x ∉ s; rw [show M.mass x = a from hx]; exact ha) _)
    simpa [massAngularTrace, angularTrace] using h

end NestedSampling.Model
