module

public import RadialInverse
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! # Polar representation of the prior sublevel CDF about the potential minimum -/

@[expose] public section
open MeasureTheory Set Metric
open scoped ENNReal
namespace NestedSampling.Model
variable {d : ℕ}
noncomputable section
/-- Polar integration over all directions and positive radii in physical space. -/
theorem integral_eq_integral_sphere [Nontrivial (Point d)] (f : Point d → ℝ) (hf : Integrable f) :
    ∫ x, f x = ∫ w : sphere (0 : Point d) 1, ∫ r in Ioi (0 : ℝ),
      r ^ (d-1) * f (r • w.val) ∂volume ∂(volume : Measure (Point d)).toSphere := by
  let E := Point d
  let μ : Measure E := volume
  let e := homeomorphUnitSphereProd E
  let g := fun u : sphere (0 : E) 1 × Ioi (0 : ℝ) => f (u.2.val • u.1.val)
  have he (x : ({0}ᶜ : Set E)) : g (e x) = f x.val :=
    congrArg f (congrArg Subtype.val (e.symm_apply_apply x))
  have hmp := μ.measurePreserving_homeomorphUnitSphereProd
  have hg : Integrable g (μ.toSphere.prod (.volumeIoiPow (Module.finrank ℝ E - 1))) := by
    rw [← hmp.integrable_comp_emb e.measurableEmbedding]
    change Integrable (fun x => g (e x)) _
    simp_rw [he]
    exact (integrableOn_iff_comap_subtypeVal (measurableSet_singleton (0 : E)).compl).mp hf.integrableOn
  calc
    _ = ∫ x : ({0}ᶜ : Set E), f x.val ∂μ.comap (↑) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl f, restrict_compl_singleton]
    _ = ∫ z, g z ∂μ.toSphere.prod (.volumeIoiPow (Module.finrank ℝ E - 1)) := by
      simpa only [← he] using hmp.integral_comp e.measurableEmbedding g
    _ = _ := by
      rw [integral_prod _ hg]
      apply integral_congr_ae
      filter_upwards with w
      change (∫ r : Ioi (0 : ℝ), f (r.val • w.val) ∂.volumeIoiPow (Module.finrank ℝ E - 1)) = _
      simp only [E, Point, finrank_euclideanSpace_fin, Measure.volumeIoiPow, ENNReal.ofReal]
      rw [integral_withDensity_eq_integral_smul (measurable_subtype_coe.pow_const _).real_toNNReal,
        integral_subtype_comap measurableSet_Ioi (fun r : ℝ => Real.toNNReal (r ^ (d - 1)) • f (r • w.val))]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      simp [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr.le _)]

/-- The physical prior density is integrable with respect to Lebesgue measure. -/
theorem integrable_priorDensity (M : Model d) : Integrable M.p volume := by
  refine ⟨M.p_smooth.continuous.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => (M.p_pos x).le)).mpr ?_⟩
  rw [M.normalized]
  exact ENNReal.one_lt_top

/-- On each direction the potential sublevel cuts out the interval from zero to the unique
energy radius. The sphere measure is the one induced by physical Lebesgue measure. -/
theorem sublevelCDF_eq_sphere_integral (M : Model d) (m : Point d) (hm : M.V m = 0)
    {v : ℝ} (hv : 0 < v) :
    M.sublevelCDF v = ∫ w : sphere (0 : Point d) 1, ∫ r in 0..M.energyRadius m w v,
      r ^ (d-1) * M.p (m + r • w.val) ∂volume ∂(volume : Measure (Point d)).toSphere := by
  classical
  let : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr M.dim
  let S := {x | M.V x ≤ v}
  let f := S.indicator M.p
  have hS : MeasurableSet S := measurableSet_le M.V_smooth.continuous.measurable measurable_const
  have hf : Integrable f volume := M.integrable_priorDensity.indicator hS
  have hshift : Integrable (fun x => f (m + x)) volume :=
    (measurePreserving_add_left volume m).integrable_comp_of_integrable hf
  calc
    M.sublevelCDF v = ∫ x in S, M.p x := by
      change (volume.withDensity (fun x => ENNReal.ofReal (M.p x))).real S = _
      rw [withDensity_real_apply _ hS, integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun x => (M.p_pos x).le) M.p_smooth.continuous.aestronglyMeasurable]
    _ = ∫ x, f (m + x) := by rw [integral_add_left_eq_self, ← integral_indicator hS]
    _ = _ := by
      rw [integral_eq_integral_sphere _ hshift]
      apply integral_congr_ae
      filter_upwards with w
      let R := M.energyRadius m w v
      let g := fun r : ℝ => r ^ (d-1) * M.p (m + r • w.val)
      have hg : (∫ r in Ioi (0 : ℝ), r ^ (d-1) * f (m + r • w.val)) =
          ∫ r in Ioi (0 : ℝ), (Iic R).indicator g r := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro r hr
        have hcut : (m + r • w.val ∈ S) ↔ r ≤ R :=
          M.rayPotential_le_iff_le_energyRadius hm w hr.le hv.le
        by_cases h : r ≤ R
        · simp [f, g, h, hcut.mpr h]
        · simp [f, g, h, mt hcut.mp h]
      rw [hg, setIntegral_indicator measurableSet_Iic, intervalIntegral.integral_of_le
        (M.energyRadius_nonneg m w v)]
      rfl

end
end NestedSampling.Model
