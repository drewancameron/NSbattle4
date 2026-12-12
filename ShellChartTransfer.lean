module

public import SurfaceChartAreaFormula
public import ShellChartSmooth
public import SurfaceAreaChart

/-! # Transfer of spherical area to the shell in regular coordinates (G2.15–16) -/

@[expose] public section
noncomputable section
open Set Metric MeasureTheory InnerProductSpace Module

namespace NestedSampling.Model

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The spherical differential lands in the tangent hyperplane. Composing
with the radial tangent map multiplies rectangular volume by the shell factor. -/
theorem normDet_fderiv_shellPoint_chart (M : Model d) {m : Point d} (hm : M.V m = 0)
    {v : ℝ} (hv : 0 < v) (hd : finrank ℝ E = d - 1)
    {c : E → sphere (0 : Point d) 1} {x : E}
    (hc : DifferentiableAt ℝ (fun y => (c y : Point d)) x)
    (hP : DifferentiableAt ℝ (M.shellPoint m v ∘ c) x) :
    (fderiv ℝ (M.shellPoint m v ∘ c) x).toLinearMap.normDet =
      M.radialSurfaceFactor m v (c x) *
        (fderiv ℝ (fun y => (c y : Point d)) x).toLinearMap.normDet := by
  let K := (ℝ ∙ (c x : Point d))ᗮ
  let A := (fderiv ℝ (fun y => (c y : Point d)) x).toLinearMap
  let B := (fderiv ℝ (M.shellPoint m v ∘ c) x).toLinearMap
  have hAB (e : E) : ∃ he : A e ∈ K, B e = M.radialTangentMap m v (c x) ⟨A e, he⟩ := by
    let L := fun t : ℝ => x + t • e
    have hL : HasDerivAt L e 0 := by
      simpa [L] using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add x
    have h0 : L 0 = x := by simp [L]
    have hc' : HasDerivAt (fun t => (c (L t) : Point d)) (A e) 0 :=
      (show HasFDerivAt (fun y => (c y : Point d)) (fderiv ℝ (fun y => (c y : Point d)) x)
        (L 0) by rw [h0]; exact hc.hasFDerivAt).comp_hasDerivAt 0 hL
    have hp' : HasDerivAt (fun t => M.shellPoint m v (c (L t))) (B e) 0 :=
      (show HasFDerivAt (M.shellPoint m v ∘ c) (fderiv ℝ (M.shellPoint m v ∘ c) x)
        (L 0) by rw [h0]; exact hP.hasFDerivAt).comp_hasDerivAt 0 hL
    have h := M.hasDerivAt_shellPoint_radialTangentMap hm hv (c := fun t => c (L t)) hc'
    rw [h0] at h
    obtain ⟨he, hh⟩ := h
    exact ⟨he, hp'.unique hh⟩
  have hr : finrank ℝ E = finrank ℝ K := by
    have hw : (c x : Point d) ≠ 0 :=
      norm_ne_zero_iff.mp ((norm_eq_of_mem_sphere (c x)).trans_ne one_ne_zero)
    have h := (ℝ ∙ (c x : Point d)).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hw, finrank_euclideanSpace_fin] at h
    unfold K
    omega
  have hB : B = (M.radialTangentMap m v (c x)).comp (A.codRestrict K (fun e => (hAB e).choose)) :=
    LinearMap.ext fun e => (hAB e).choose_spec
  change B.normDet = _ * A.normDet
  rw [hB, LinearMap.normDet_comp_of_finrank_eq _ _ hr, LinearMap.normDet_codRestrict,
    M.normDet_radialTangentMap hm hv]

theorem radialSurfaceFactor_pos (M : Model d) {m : Point d} (hm : M.V m = 0) {v : ℝ}
    (hv : 0 < v) (w : sphere (0 : Point d) 1) : 0 < M.radialSurfaceFactor m v w :=
  div_pos (mul_pos (pow_pos (M.energyRadius_pos hm w hv) _)
    (norm_pos_iff.mpr (M.gradient_potential_ne_zero ((M.potential_shellPoint hm hv.le w).trans_gt hv))))
    (M.energySlope_pos hm w hv)

variable [MeasurableSpace E] [BorelSpace E]

/-- G2.15 on the image of a regular, injective, full-dimensional chart
of directions. The area measures of the two charts share a Euclidean
parameter measure, with the radial surface factor as their ratio. -/
theorem shellPoint_image_chart_area (M : Model d) {m : Point d} (hm : M.V m = 0)
    {v : ℝ} (hv : 0 < v) (hd : finrank ℝ E = d - 1)
    (c : E → sphere (0 : Point d) 1)
    (hc : ContDiff ℝ 1 (fun y => (c y : Point d)))
    (hi : Function.Injective c)
    (ha : ∀ x, Function.Injective (fderiv ℝ (fun y => (c y : Point d)) x))
    (s : Set E) (hs : MeasurableSet s) :
    Measure.euclideanHausdorffMeasure (d - 1) (M.shellPoint m v '' (c '' s)) =
      ∫⁻ w in c '' s, ENNReal.ofReal (M.radialSurfaceFactor m v w)
        ∂(volume : Measure (Point d)).toSphere := by
  let f := fun y => (c y : Point d)
  let g := M.shellPoint m v ∘ c
  let J := fun x => ENNReal.ofReal (fderiv ℝ f x).toLinearMap.normDet
  have hmc : Measurable c :=
    (show Continuous c from Topology.IsInducing.subtypeVal.continuous_iff.mpr hc.continuous).measurable
  have hg : ContDiff ℝ 1 g := contDiff_iff_contDiffAt.mpr fun _ =>
    M.contDiffAt_shellPoint_chart hm (c := c) (v := fun _ => v)
      hc.contDiffAt contDiffAt_const hv
  have hid (x : E) : (fderiv ℝ g x).toLinearMap.normDet =
      M.radialSurfaceFactor m v (c x) * (fderiv ℝ f x).toLinearMap.normDet :=
    M.normDet_fderiv_shellPoint_chart hm hv hd (c := c)
      (hc.differentiable (by decide) x) (hg.differentiable (by decide) x)
  have hia (x : E) : Function.Injective (fderiv ℝ g x) := by
    apply ((fderiv ℝ g x).toLinearMap.normDet_ne_zero_tfae.out 1 5).mp
    rw [hid x]
    exact mul_ne_zero (M.radialSurfaceFactor_pos hm hv _).ne'
      (((fderiv ℝ f x).toLinearMap.normDet_ne_zero_tfae.out 5 1).mp (ha x))
  have hfi : Function.Injective f := Subtype.val_injective.comp hi
  have hgi : Function.Injective g := (M.isClosedEmbedding_shellPoint hm hv).injective.comp hi
  have hμ : (volume : Measure (Point d)).toSphere.restrict (c '' s) =
      ((volume.restrict s).withDensity J).map c := by
    ext t ht
    rw [Measure.restrict_apply ht, Measure.map_apply hmc ht, withDensity_apply _ (hmc ht),
      Measure.restrict_restrict (hmc ht), ← image_preimage_inter,
      volume_toSphere_eq_area, finrank_euclideanSpace_fin, ← hd,
      ← isometry_subtype_coe.euclideanHausdorffMeasure_image, image_image]
    exact chart_area_formula_of_contDiff hc hfi ha _ ((hmc ht).inter hs)
  have hmJ := (M.continuous_radialSurfaceFactor hm hv).measurable.ennreal_ofReal
  rw [hμ, lintegral_map hmJ hmc, lintegral_withDensity_eq_lintegral_mul (volume.restrict s)
    (f := J) (g := fun x => ENNReal.ofReal (M.radialSurfaceFactor m v (c x)))
    (continuous_chart_normDet hc).measurable.ennreal_ofReal (hmJ.comp hmc), ← hd,
    ← image_comp, chart_area_formula_of_contDiff hg hgi hia s hs]
  apply lintegral_congr
  intro x
  rw [hid, ENNReal.ofReal_mul (M.radialSurfaceFactor_pos hm hv _).le, mul_comm]
  rfl

end NestedSampling.Model
