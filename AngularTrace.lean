module

public import MassRegularity
public import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Angular representation of the boundary law on positive energy shells -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped Topology

namespace NestedSampling.Model
variable {d : ℕ}

/-- Physical point reached on a unit ray at the specified energy. -/
def shellPoint (M : Model d) (m : Point d) (v : ℝ) (w : sphere (0 : Point d) 1) : Point d :=
  m + M.energyRadius m w v • (w : Point d)

theorem continuous_shellPoint (M : Model d) {m : Point d} (hm : M.V m = 0) :
    Continuous (Function.uncurry (M.shellPoint m)) :=
  continuous_const.add ((M.continuous_energyRadius hm).smul (continuous_subtype_val.comp continuous_snd))

theorem potential_shellPoint (M : Model d) {m : Point d} (hm : M.V m = 0) {v : ℝ}
    (hv : 0 ≤ v) (w : sphere (0 : Point d) 1) : M.V (M.shellPoint m v w) = v :=
  M.rayPotential_energyRadius hm w hv

theorem mass_shellPoint (M : Model d) {m : Point d} (hm : M.V m = 0) {v : ℝ}
    (hv : 0 ≤ v) (w : sphere (0 : Point d) 1) :
    M.mass (M.shellPoint m v w) = M.sublevelCDF v :=
  congrArg M.sublevelCDF (M.potential_shellPoint hm hv w)

/-- Integral of the physical test on the energy shell, normalized by the energy CDF derivative. -/
def angularTrace (M : Model d) (m : Point d) (v : ℝ) (f : Point d → ℝ) : ℝ :=
  (∫ w, M.radialPriorDensity m w v * f (M.shellPoint m v w)
    ∂(volume : Measure (Point d)).toSphere) / deriv M.sublevelCDF v

theorem angularTrace_one (M : Model d) {m : Point d} (hm : M.V m = 0) {v : ℝ} (hv : 0 < v) :
    M.angularTrace m v (fun _ => 1) = 1 := by
  simp [angularTrace, ← (M.hasDerivAt_sublevelCDF hm hv).deriv, (M.deriv_sublevelCDF_pos hv).ne']

private theorem integrable_density (M : Model d) {m : Point d} (hm : M.V m = 0)
    {v : ℝ} (hv : 0 < v) :
    Integrable (fun w => M.radialPriorDensity m w v) (volume : Measure (Point d)).toSphere := by
  have hc : Continuous (fun w => M.radialPriorDensity m w v) := by
    rw [← continuousOn_univ]
    exact (M.continuousOn_radialPriorDensity hm).comp
      (f := fun w : sphere (0 : Point d) 1 => (v, w))
      (continuous_const.prodMk continuous_id).continuousOn (fun w _ => ⟨hv, mem_univ w⟩)
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Radial weights integrate every bounded Borel test on every positive energy shell. -/
theorem integrable_angularTrace (M : Model d) {m : Point d} (hm : M.V m = 0) {v : ℝ}
    (hv : 0 < v) {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    Integrable (fun w => M.radialPriorDensity m w v * f (M.shellPoint m v w))
      (volume : Measure (Point d)).toSphere := by
  have hρ := integrable_density M hm hv
  have hs : Continuous (M.shellPoint m v) :=
    (M.continuous_shellPoint hm).comp (f := fun w : sphere (0 : Point d) 1 => (v, w))
      (continuous_const.prodMk continuous_id)
  apply (hρ.mul_const B).mono'
  · exact hρ.aestronglyMeasurable.mul (hf.comp hs.measurable).aestronglyMeasurable
  · exact ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (M.radialPriorDensity_pos hm w hv)]
      exact mul_le_mul_of_nonneg_left (hB _) (M.radialPriorDensity_pos hm w hv).le

theorem abs_angularTrace_le (M : Model d) {m : Point d} (hm : M.V m = 0) {v : ℝ}
    (hv : 0 < v) {f : Point d → ℝ} {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    |M.angularTrace m v f| ≤ B := by
  rw [angularTrace, abs_div, abs_of_pos (M.deriv_sublevelCDF_pos hv),
    div_le_iff₀ (M.deriv_sublevelCDF_pos hv), mul_comm B, (M.hasDerivAt_sublevelCDF hm hv).deriv,
    ← integral_mul_const]
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le ((integrable_density M hm hv).mul_const B)
  exact ae_of_all _ fun w => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (M.radialPriorDensity_pos hm w hv)]
    exact mul_le_mul_of_nonneg_left (hB _) (M.radialPriorDensity_pos hm w hv).le

theorem continuousOn_angularTrace (M : Model d) {m : Point d} (hm : M.V m = 0)
    {f : Point d → ℝ} (hf : Continuous f) :
    ContinuousOn (fun v => M.angularTrace m v f) (Ioi 0) := by
  apply ContinuousOn.div _ M.continuousOn_deriv_sublevelCDF (fun v hv => (M.deriv_sublevelCDF_pos hv).ne')
  apply continuousOn_integral_of_compact_support (μ := (volume : Measure (Point d)).toSphere)
    (k := univ) isCompact_univ
  · exact (M.continuousOn_radialPriorDensity hm).mul (hf.comp (M.continuous_shellPoint hm)).continuousOn
  · simp

theorem sublevelCDF_zero (M : Model d) : M.sublevelCDF 0 = 0 := by
  obtain ⟨m, hm⟩ := M.minimum_zero
  have h : M.sublevelCDF (M.V m) = 0 := (M.mass_eq_zero_iff m).mpr hm
  simpa only [hm] using h

theorem sublevelCDF_mem_Ioo (M : Model d) {v : ℝ} (hv : 0 < v) :
    M.sublevelCDF v ∈ Ioo 0 1 := by
  constructor
  · rw [← sublevelCDF_zero M]
    exact M.strictMonoOn_sublevelCDF le_rfl hv.le hv
  · exact (M.strictMonoOn_sublevelCDF hv.le (show 0 ≤ v + 1 by linarith) (by linarith)).trans_le
      (show M.sublevelCDF (v + 1) ≤ 1 from measureReal_le_one)

/-- On positive energies the prior CDF is an order isomorphism onto the interior mass interval. -/
def energyMassIso (M : Model d) : Ioi (0 : ℝ) ≃o Ioo (0 : ℝ) 1 := by
  let F : Ioi (0 : ℝ) → Ioo (0 : ℝ) 1 := fun v => ⟨M.sublevelCDF v, sublevelCDF_mem_Ioo M v.2⟩
  refine StrictMono.orderIsoOfSurjective F (fun x y hxy =>
    M.strictMonoOn_sublevelCDF x.2.le y.2.le hxy) ?_
  intro a
  have hlim : Tendsto M.sublevelCDF atTop (𝓝 1) := M.sublevelCDF_eq_cdf ▸ tendsto_cdf_atTop _
  obtain ⟨b, hb⟩ := (hlim.eventually (Ioi_mem_nhds a.2.2)).exists
  obtain ⟨v, hv⟩ := intermediate_value_univ (0 : ℝ) b M.continuous_sublevelCDF
    (show (a : ℝ) ∈ Icc (M.sublevelCDF 0) (M.sublevelCDF b) from
      ⟨(sublevelCDF_zero M).trans_le a.2.1.le, hb.le⟩)
  refine ⟨⟨v, ?_⟩, Subtype.ext hv⟩
  exact lt_of_not_ge fun h => a.2.1.not_ge (hv ▸ (M.monotone_sublevelCDF h).trans_eq (sublevelCDF_zero M))

theorem energyMassIso_apply (M : Model d) (v : Ioi (0 : ℝ)) :
    (M.energyMassIso v : ℝ) = M.sublevelCDF v := rfl

attribute [local irreducible] energyMassIso

/-- The normalized angular law indexed by the actual mass coordinate. -/
def massAngularTrace (M : Model d) (m : Point d) (a : Ioo (0 : ℝ) 1) (f : Point d → ℝ) : ℝ :=
  M.angularTrace m (M.energyMassIso.symm a) f

theorem massAngularTrace_one (M : Model d) {m : Point d} (hm : M.V m = 0) (a : Ioo (0 : ℝ) 1) :
    M.massAngularTrace m a (fun _ => 1) = 1 :=
  M.angularTrace_one hm (M.energyMassIso.symm a).2

theorem continuous_massAngularTrace (M : Model d) {m : Point d} (hm : M.V m = 0)
    {f : Point d → ℝ} (hf : Continuous f) : Continuous (fun a => M.massAngularTrace m a f) :=
  (continuousOn_iff_continuous_domRestrict.mp (M.continuousOn_angularTrace hm hf)).comp
    M.energyMassIso.symm.continuous

/-- The physical point used in the trace lies on the requested mass level in every direction. -/
theorem mass_shellPoint_inverse (M : Model d) {m : Point d} (hm : M.V m = 0) (a : Ioo (0 : ℝ) 1)
    (w : sphere (0 : Point d) 1) :
    M.mass (M.shellPoint m (M.energyMassIso.symm a) w) = a := by
  rw [M.mass_shellPoint hm (M.energyMassIso.symm a).2.le, ← M.energyMassIso_apply,
    M.energyMassIso.apply_symm_apply]

/-- Density on the unit sphere for the boundary at an interior mass. -/
def angularWeight (M : Model d) (m : Point d) (a : Ioo (0 : ℝ) 1) (w : sphere (0 : Point d) 1) : ℝ :=
  let v : ℝ := M.energyMassIso.symm a
  M.radialPriorDensity m w v / deriv M.sublevelCDF v

theorem continuous_angularWeight (M : Model d) {m : Point d} (hm : M.V m = 0) :
    Continuous (Function.uncurry (M.angularWeight m)) := by
  let V : Ioo (0 : ℝ) 1 → ℝ := fun a => M.energyMassIso.symm a
  have hV : Continuous V := continuous_subtype_val.comp (f := M.energyMassIso.symm) M.energyMassIso.symm.continuous
  have hρ : Continuous (fun z : Ioo (0 : ℝ) 1 × sphere (0 : Point d) 1 =>
      M.radialPriorDensity m z.2 (V z.1)) :=
    (M.continuousOn_radialPriorDensity hm).comp_continuous
      (f := fun z : Ioo (0 : ℝ) 1 × sphere (0 : Point d) 1 => (V z.1, z.2))
      ((hV.comp continuous_fst).prodMk continuous_snd) (fun z => ⟨(M.energyMassIso.symm z.1).2, trivial⟩)
  exact hρ.div (M.continuousOn_deriv_sublevelCDF.comp_continuous
    (f := fun z : Ioo (0 : ℝ) 1 × sphere (0 : Point d) 1 => V z.1) (hV.comp continuous_fst)
    (fun z => (M.energyMassIso.symm z.1).2)) (fun z => (M.deriv_sublevelCDF_pos (M.energyMassIso.symm z.1).2).ne')

private theorem angularWeight_pos (M : Model d) {m : Point d} (hm : M.V m = 0) (a : Ioo (0 : ℝ) 1)
    (w : sphere (0 : Point d) 1) : 0 < M.angularWeight m a w :=
  div_pos (M.radialPriorDensity_pos hm w (M.energyMassIso.symm a).2)
    (M.deriv_sublevelCDF_pos (M.energyMassIso.symm a).2)

theorem angularWeight_integral (M : Model d) {m : Point d} (hm : M.V m = 0) (a : Ioo (0 : ℝ) 1) :
    ∫ w, M.angularWeight m a w ∂(volume : Measure (Point d)).toSphere = 1 := by
  simp only [angularWeight, integral_div, ← (M.hasDerivAt_sublevelCDF hm (M.energyMassIso.symm a).2).deriv,
    div_self (M.deriv_sublevelCDF_pos (M.energyMassIso.symm a).2).ne']

theorem continuous_massShellPoint (M : Model d) {m : Point d} (hm : M.V m = 0) :
    Continuous (fun z : Ioo (0 : ℝ) 1 × sphere (0 : Point d) 1 => M.shellPoint m (M.energyMassIso.symm z.1) z.2) :=
  by
  let V : Ioo (0 : ℝ) 1 → ℝ := fun a => M.energyMassIso.symm a
  have hV : Continuous V := continuous_subtype_val.comp (f := M.energyMassIso.symm) M.energyMassIso.symm.continuous
  exact (M.continuous_shellPoint hm).comp
    (f := fun z : Ioo (0 : ℝ) 1 × sphere (0 : Point d) 1 => (V z.1, z.2))
    ((hV.comp continuous_fst).prodMk continuous_snd)

/-- The angular probability measure on physical space, parametrized measurably by interior mass. -/
def massAngularKernel (M : Model d) {m : Point d} (hm : M.V m = 0) : Kernel (Ioo (0 : ℝ) 1) (Point d) where
  toFun a := ((volume : Measure (Point d)).toSphere.withDensity
    (fun w => ENNReal.ofReal (M.angularWeight m a w))).map (M.shellPoint m (M.energyMassIso.symm a))
  measurable' := by
    classical
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    let P := fun z : Ioo (0 : ℝ) 1 × sphere (0 : Point d) 1 => M.shellPoint m (M.energyMassIso.symm z.1) z.2
    let W := fun z : Ioo (0 : ℝ) 1 × sphere (0 : Point d) 1 => ENNReal.ofReal (M.angularWeight m z.1 z.2)
    have hP : Measurable P := (M.continuous_massShellPoint hm).measurable
    have hW : Measurable W := (M.continuous_angularWeight hm).measurable.ennreal_ofReal
    have hmeas := Measurable.lintegral_prod_right' (ν := (volume : Measure (Point d)).toSphere) (hW.indicator (hP hs))
    convert hmeas using 1
    funext a
    symm
    have hPa : Measurable (M.shellPoint m (M.energyMassIso.symm a)) := hP.comp (f := fun w : sphere (0 : Point d) 1 => (a, w)) measurable_prodMk_left
    rw [Measure.map_apply hPa hs, withDensity_apply _ (hPa hs),
      ← lintegral_indicator (hPa hs)]
    apply lintegral_congr
    intro w
    by_cases hw : P (a,w) ∈ s <;> simp [Set.indicator, P, W] at hw ⊢

theorem integral_massAngularKernel (M : Model d) {m : Point d} (hm : M.V m = 0)
    (a : Ioo (0 : ℝ) 1) {f : Point d → ℝ} (hf : Measurable f) :
    ∫ x, f x ∂M.massAngularKernel hm a = M.massAngularTrace m a f := by
  have hP : Measurable (M.shellPoint m (M.energyMassIso.symm a)) :=
    (M.continuous_massShellPoint hm).measurable.comp (f := fun w : sphere (0 : Point d) 1 => (a, w)) measurable_prodMk_left
  have hW : Measurable (M.angularWeight m a) :=
    (M.continuous_angularWeight hm).measurable.comp (f := fun w : sphere (0 : Point d) 1 => (a, w)) measurable_prodMk_left
  change ∫ x, f x ∂Measure.map _ _ = _
  rw [integral_map hP.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hW.ennreal_ofReal (ae_of_all _ fun w => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul, massAngularTrace, angularTrace, ← integral_div]
  congr 1
  funext w
  rw [ENNReal.toReal_ofReal (M.angularWeight_pos hm a w).le, angularWeight]
  ring

instance massAngularKernel_isMarkovKernel (M : Model d) {m : Point d} (hm : M.V m = 0) :
    IsMarkovKernel (M.massAngularKernel hm) := by
  constructor
  intro a
  constructor
  have hP : Measurable (M.shellPoint m (M.energyMassIso.symm a)) :=
    (M.continuous_massShellPoint hm).measurable.comp (f := fun w : sphere (0 : Point d) 1 => (a, w)) measurable_prodMk_left
  change Measure.map _ _ univ = _
  rw [Measure.map_apply hP MeasurableSet.univ, preimage_univ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal, M.angularWeight_integral hm a, ENNReal.ofReal_one]
  · exact (integrable_density M hm (M.energyMassIso.symm a).2).div_const _
  · exact ae_of_all _ fun w => (M.angularWeight_pos hm a w).le

/-- Joint measurability of boundary averages for a measurable moving mass and parametrized Borel tests. -/
theorem measurable_massAngularTrace {A : Type*} [MeasurableSpace A] (M : Model d)
    {m : Point d} (hm : M.V m = 0) {a : A → Ioo (0 : ℝ) 1} (ha : Measurable a)
    {f : A → Point d → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun t => M.massAngularTrace m (a t) (f t)) := by
  let κ := (M.massAngularKernel hm).comap a ha
  have h := hf.stronglyMeasurable.integral_kernel_prod_right (κ := κ)
  convert h.measurable using 1
  exact funext fun t => (M.integral_massAngularKernel hm (a t) hf.of_uncurry_left).symm

/-- Equality of tests on this single physical level is sufficient to identify their angular averages. -/
theorem massAngularTrace_congr (M : Model d) {m : Point d} (hm : M.V m = 0)
    (a : Ioo (0 : ℝ) 1) {f g : Point d → ℝ} (hfg : EqOn f g {x | M.mass x = a}) :
    M.massAngularTrace m a f = M.massAngularTrace m a g := by
  unfold massAngularTrace angularTrace
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun w => congrArg _ (hfg (M.mass_shellPoint_inverse hm a w))

/-- The radial parametrization covers every physical point at the specified nonzero mass. -/
theorem range_massShellPoint (M : Model d) {m : Point d} (hm : M.V m = 0)
    (a : Ioo (0 : ℝ) 1) :
    range (M.shellPoint m (M.energyMassIso.symm a)) = {x | M.mass x = a} := by
  ext x
  constructor
  · rintro ⟨w, rfl⟩
    exact M.mass_shellPoint_inverse hm a w
  · intro hx
    have hV : 0 < M.V x := (M.V_nonneg x).lt_of_ne fun h =>
      a.2.1.ne' (hx ▸ (M.mass_eq_zero_iff x).mpr h.symm)
    let v : Ioi (0 : ℝ) := ⟨M.V x, hV⟩
    have ha : M.energyMassIso v = a := by
      apply Subtype.ext
      rw [M.energyMassIso_apply]
      exact hx
    have hxm : x - m ≠ 0 := fun h => hV.ne' ((sub_eq_zero.mp h) ▸ hm)
    let w : sphere (0 : Point d) 1 := ⟨‖x - m‖⁻¹ • (x - m), mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hxm)])⟩
    have hxw : m + ‖x - m‖ • (w : Point d) = x := by
      simp [w, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hxm), add_comm m]
    have hpot : M.rayPotential m w ‖x - m‖ = M.V x := congrArg M.V hxw
    refine ⟨w, ?_⟩
    rw [← ha, M.energyMassIso.symm_apply_apply]
    change m + M.energyRadius m w (M.V x) • (w : Point d) = x
    rw [← hpot, M.energyRadius_rayPotential hm w (norm_nonneg _), hxw]

/-- The support of the angular probability kernel is exactly the entire physical mass shell. -/
theorem support_massAngularKernel (M : Model d) {m : Point d} (hm : M.V m = 0) (a : Ioo (0 : ℝ) 1) :
    (M.massAngularKernel hm a).support = {x | M.mass x = a} := by
  let P := M.shellPoint m (M.energyMassIso.symm a)
  let μ := (volume : Measure (Point d)).toSphere
  let ν := μ.withDensity (fun w => ENNReal.ofReal (M.angularWeight m a w))
  have hP : Continuous P := (M.continuous_shellPoint hm).comp
    (f := fun w : sphere (0 : Point d) 1 => ((M.energyMassIso.symm a : ℝ), w))
    (continuous_const.prodMk continuous_id)
  have hW : Measurable (M.angularWeight m a) :=
    (M.continuous_angularWeight hm).measurable.comp (f := fun w : sphere (0 : Point d) 1 => (a, w)) measurable_prodMk_left
  have hν : μ ≪ ν := withDensity_absolutelyContinuous' hW.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun w => (ENNReal.ofReal_pos.mpr (M.angularWeight_pos hm a w)).ne')
  have hclosed : IsClosed {x | M.mass x = (a : ℝ)} := isClosed_eq M.continuous_mass continuous_const
  have hrange : range P = {x | M.mass x = a} := M.range_massShellPoint hm a
  change (ν.map P).support = _
  ext x
  rw [(nhds_basis_opens x).mem_measureSupport]
  constructor
  · intro hx
    by_contra h
    have hpos := hx _ (show x ∈ {y | M.mass y = (a : ℝ)}ᶜ ∧ IsOpen {y | M.mass y = (a : ℝ)}ᶜ from
      ⟨h, hclosed.isOpen_compl⟩)
    rw [Measure.map_apply hP.measurable hclosed.isOpen_compl.measurableSet, ← hrange,
      preimage_compl, preimage_range, compl_univ, measure_empty] at hpos
    exact hpos.false
  · intro hx U hU
    obtain ⟨w, rfl⟩ := hrange.symm ▸ hx
    rw [Measure.map_apply hP.measurable hU.2.measurableSet]
    exact hν.pos_mono ((hU.2.preimage hP).measure_pos μ ⟨w, hU.1⟩)

end NestedSampling.Model
