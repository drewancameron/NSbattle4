module

public import PolarSublevel
public import RadialDensity
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Positive derivative of the sublevel CDF and regularity of the mass coordinate -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric InnerProductSpace
open scoped Topology
namespace NestedSampling.Model
private theorem hasDerivAt_integral_compact {A : Type*} [TopologicalSpace A] [CompactSpace A]
    [MeasurableSpace A] [BorelSpace A] (μ : Measure A) [IsFiniteMeasure μ]
    (P G : ℝ → A → ℝ)
    (hP : ∀ v, 0 < v → Continuous (P v))
    (hG : ContinuousOn (Function.uncurry G) (Ioi 0 ×ˢ univ))
    (hderiv : ∀ v, 0 < v → ∀ a, HasDerivAt (fun u => P u a) (G v a) v)
    {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun u => ∫ a, P u a ∂μ) (∫ a, G v a ∂μ) v := by
  let band := Icc (v/2) (v+1)
  have hpos {u : ℝ} (hu : u ∈ band) : 0 < u := (half_pos hv).trans_le hu.1
  have hband : band ∈ 𝓝 v := Icc_mem_nhds (half_lt_self hv) (by linarith)
  have hc : ContinuousOn (fun q : ℝ × A => ‖G q.1 q.2‖) (band ×ˢ univ) :=
    hG.norm.mono (fun q hq => ⟨hpos hq.1, hq.2⟩)
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod (isCompact_univ (X := A))).bddAbove_image hc
  have hGc : Continuous (G v) := by
    rw [← continuousOn_univ]
    exact hG.comp (continuous_const.prodMk continuous_id).continuousOn (fun a _ => ⟨hv, mem_univ a⟩)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (s := band) hband
    (Filter.mem_of_superset hband fun u hu => (hP u (hpos hu)).aestronglyMeasurable)
    ((hP v hv).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hGc.aestronglyMeasurable (bound := fun _ => B)
    (ae_of_all _ fun a u hu => hB (mem_image_of_mem _ (show (u,a) ∈ band ×ˢ univ from ⟨hu, mem_univ a⟩)))
    (integrable_const _) (ae_of_all _ fun a u hu => hderiv u (hpos hu) a)).2

variable {d : ℕ}

/-- On a positive energy shell the derivative of the prior CDF is the angular
integral of the radial prior density about the minimum. -/
theorem hasDerivAt_sublevelCDF (M : Model d) {m : Point d} (hm : M.V m = 0) {v : ℝ} (hv : 0 < v) :
    HasDerivAt M.sublevelCDF
      (∫ w, M.radialPriorDensity m w v ∂(volume : Measure (Point d)).toSphere) v := by
  have hd := hasDerivAt_integral_compact (volume : Measure (Point d)).toSphere
    (fun u w => M.radialPriorPrimitive m w u) (fun u w => M.radialPriorDensity m w u)
    (fun u _ => (M.continuous_radialPriorPrimitive hm).comp
      (f := fun w : sphere (0 : Point d) 1 => (u, w)) (continuous_const.prodMk continuous_id))
    (M.continuousOn_radialPriorDensity hm) (fun u hu w => M.hasDerivAt_radialPriorPrimitive hm w hu) hv
  exact hd.congr_of_eventuallyEq ((lt_mem_nhds hv).mono fun u hu => M.sublevelCDF_eq_sphere_integral m hm hu)

/-- The angular density is continuous and strictly positive at every direction for positive energy.
The induced sphere measure has positive total mass. -/
theorem deriv_sublevelCDF_pos (M : Model d) {v : ℝ} (hv : 0 < v) : 0 < deriv M.sublevelCDF v := by
  obtain ⟨m, hm⟩ := M.minimum_zero
  let : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr M.dim
  have hcont : Continuous (fun w => M.radialPriorDensity m w v) := by
    rw [← continuousOn_univ]
    exact (M.continuousOn_radialPriorDensity hm).comp
      (f := fun w : sphere (0 : Point d) 1 => (v, w))
      (continuous_const.prodMk continuous_id).continuousOn (fun w _ => ⟨hv, mem_univ w⟩)
  have hsupp : Function.support (fun w => M.radialPriorDensity m w v) = univ :=
    eq_univ_of_forall fun w => (M.radialPriorDensity_pos hm w hv).ne'
  rw [(M.hasDerivAt_sublevelCDF hm hv).deriv,
    integral_pos_iff_support_of_nonneg (fun w => (M.radialPriorDensity_pos hm w hv).le)
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)), hsupp]
  exact pos_iff_ne_zero.mpr (mt Measure.measure_univ_eq_zero.mp volume.toSphere_ne_zero)

theorem continuousOn_deriv_sublevelCDF (M : Model d) : ContinuousOn (deriv M.sublevelCDF) (Ioi 0) := by
  obtain ⟨m, hm⟩ := M.minimum_zero
  exact (continuousOn_integral_of_compact_support (μ := (volume : Measure (Point d)).toSphere)
    (f := fun v w => M.radialPriorDensity m w v) isCompact_univ (M.continuousOn_radialPriorDensity hm)
    (fun _ w _ hw => (hw (mem_univ w)).elim)).congr fun v hv => (M.hasDerivAt_sublevelCDF hm hv).deriv

/-- The prior CDF is strictly increasing from the minimum throughout the positive energy range. -/
theorem strictMonoOn_sublevelCDF (M : Model d) : StrictMonoOn M.sublevelCDF (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici _) M.continuous_sublevelCDF.continuousOn
    (fun v hv => M.deriv_sublevelCDF_pos (by simpa only [interior_Ici, mem_Ioi] using hv))

end NestedSampling.Model

namespace NestedSampling
variable {d : ℕ}

/-- Regularity of the physical mass coordinate at every interior mass level. -/
theorem massRegular_of_model (M : Model d) : massRegular M := by
  have interior {x : Point d} (hx : M.mass x ∈ Ioo 0 1) : 0 < M.V x :=
    (M.V_nonneg x).lt_of_ne fun he => hx.1.ne' ((M.mass_eq_zero_iff x).mpr he.symm)
  have chain {x : Point d} (hx : M.mass x ∈ Ioo 0 1) :
      ∃ s : ℝ, 0 < s ∧ HasFDerivAt M.mass (s • fderiv ℝ M.V x) x := by
    obtain ⟨m, hm⟩ := M.minimum_zero
    have hd := M.hasDerivAt_sublevelCDF hm (interior hx)
    exact ⟨_, hd.deriv ▸ M.deriv_sublevelCDF_pos (interior hx),
      hd.comp_hasFDerivAt x ((M.V_smooth.differentiable (by decide)) x).hasFDerivAt⟩
  refine ⟨M.measurable_mass, M.map_mass, M.likelihood_lt_iff_mass_lt, ?_, ?_⟩
  · intro x hx
    obtain ⟨_, _, hd⟩ := chain hx
    exact hd.differentiableAt
  · intro x hx hz
    obtain ⟨s, hs, hd⟩ := chain hx
    have hf := hd.fderiv
    rw [← toDual_gradient, hz, map_zero, eq_comm, smul_eq_zero] at hf
    have hv := hf.resolve_left hs.ne'
    apply M.gradient_potential_ne_zero (interior hx)
    simp [gradient, hv]
end NestedSampling
