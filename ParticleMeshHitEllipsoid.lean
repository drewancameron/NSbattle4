module

public import ParticleMeshHitDimension
public import ParticleMeshHitHessian
public import ParticleMeshDeficit
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Prior mass of the Hessian ellipsoid

Dilation by a positive radius at the minimizer gives a fixed domain
for the rescaled density. Strong convexity bounds the support uniformly,
and the quadratic limit determines the integrand off a null boundary. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Real Topology NestedSampling Set Metric
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {m : Point d}

def meshEllipsoidMass (m : Point d) : ℝ :=
  M.p m * volume.real {w : Point d | meshPolarForm M m w ≤ 4}

theorem meshEllipsoidMass_pos (m : Point d) : 0 < meshEllipsoidMass M m := by
  let S := {w : Point d | meshPolarForm M m w ≤ 4}
  have hB := M.hessianLowerBound_pos
  have hbound : S ⊆ closedBall 0 (sqrt (4/M.hessianLowerBound)) := by
    intro w hw
    rw [mem_closedBall_zero_iff]
    exact (le_sqrt (norm_nonneg _) (by positivity)).mpr
      ((le_div_iff₀' hB).mpr ((M.hessian.choose_spec.2 m w).trans hw))
  have hfin : volume S ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hbound) measure_closedBall_lt_top).ne
  have hzero : meshPolarForm M m 0 < 4 := by simp [meshPolarForm]
  have hs : S ∈ 𝓝 (0 : Point d) :=
    (meshHessian_continuous M m).continuousAt.eventually_le_const hzero
  obtain ⟨a,ha,ha'⟩ := Metric.mem_nhds_iff.mp hs
  have hpos := (isOpen_ball.measure_pos volume (nonempty_ball.mpr ha)).trans_le (measure_mono ha')
  exact mul_pos (M.p_pos _) (ENNReal.toReal_pos hpos.ne' hfin)

private def meshDensity (m : Point d) (a : ℝ) (w : Point d) : ℝ :=
  if M.V (m + a • w) ≤ 2*a^2 then M.p (m + a • w) else 0

private theorem meshDensity_integral (m : Point d) {a : ℝ} (ha : 0 < a) :
    (∫ w, meshDensity M m a w) = M.sublevelCDF (2*a^2) / a^d := by
  let S := {x | M.V x ≤ 2*a^2}
  let f := fun x => S.indicator M.p (m+x)
  have hs : MeasurableSet S := measurableSet_le M.V_smooth.continuous.measurable measurable_const
  have he : meshDensity M m a = fun w => f (a • w) := by
    ext w
    simp [meshDensity,f,S,Set.indicator]
  have hi : (∫ x, f x) = M.sublevelCDF (2*a^2) := by
    unfold f
    rw [integral_add_left_eq_self,integral_indicator hs]
    change _ = (volume.withDensity (fun x => ENNReal.ofReal (M.p x))).real S
    rw [withDensity_real_apply _ hs, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun x => (M.p_pos x).le) M.p_smooth.continuous.aestronglyMeasurable]
  rw [he,Measure.integral_comp_smul_of_nonneg volume f a (hR := ha.le),
    hi,finrank_euclideanSpace_fin,smul_eq_mul,div_eq_inv_mul]

private theorem meshDensity_limit (hm : M.V m = 0) {w : Point d} (hw : meshPolarForm M m w ≠ 4) :
    Tendsto (fun a => meshDensity M m a w) (𝓝[>] 0)
      (𝓝 (if meshPolarForm M m w ≤ 4 then M.p m else 0)) := by
  have h : Tendsto (fun a : ℝ => M.V (m + a • w) / a^2) (𝓝[>] 0)
      (𝓝 (meshPolarForm M m w / 2)) := meshRay_ratio M hm w
  rcases hw.lt_or_gt with hl|hl
  · rw [ite_eq_left hl.le]
    have hP : Continuous (fun a : ℝ => M.p (m + a • w)) :=
      M.p_smooth.continuous.comp (by fun_prop : Continuous (fun a : ℝ => m + a • w))
    have hh : Tendsto (fun a : ℝ => M.p (m + a • w)) (𝓝[>] 0) (𝓝 (M.p m)) := by
      simpa using (hP.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    apply hh.congr'
    filter_upwards [h.eventually_lt_const (show meshPolarForm M m w / 2 < 2 by linarith),
      self_mem_nhdsWithin] with a ha ha'
    exact (ite_eq_left ((div_lt_iff₀ (sq_pos_of_pos ha')).mp ha).le).symm
  · rw [ite_eq_right hl.not_ge]
    apply tendsto_const_nhds.congr'
    filter_upwards [h.eventually_const_lt (show 2 < meshPolarForm M m w / 2 by linarith),
      self_mem_nhdsWithin] with a ha ha'
    exact (ite_eq_right ((lt_div_iff₀ (sq_pos_of_pos ha')).mp ha).not_ge).symm

theorem mesh_sublevel_ellipsoid (hm : M.V m = 0) :
    Tendsto (fun a : ℝ => M.sublevelCDF (2*a^2) / a^d) (𝓝[>] 0)
      (𝓝 (meshEllipsoidMass M m)) := by
  let S := {w : Point d | meshPolarForm M m w ≤ 4}
  have hs : MeasurableSet S := measurableSet_le
    (meshHessian_continuous M m).measurable measurable_const
  let g := S.indicator (fun _ => M.p m)
  have hg : (∫ w, g w) = meshEllipsoidMass M m := by
    rw [show g = S.indicator (fun _ => M.p m) from rfl,integral_indicator hs,
      setIntegral_const,smul_eq_mul,mul_comm]
    rfl
  have hB := M.hessianLowerBound_pos
  let K := sqrt (4/M.hessianLowerBound)
  let T := closedBall (0:Point d) K
  obtain ⟨P,hP⟩ := (isCompact_closedBall m K).bddAbove_image M.p_smooth.continuous.continuousOn
  let b := T.indicator (fun _ => |P|)
  have hb : Integrable b volume := (integrable_indicator_iff measurableSet_closedBall).mpr
    (integrableOn_const measure_closedBall_lt_top.ne)
  have hmeas (a : ℝ) : AEStronglyMeasurable (meshDensity M m a) volume := by
    have h : Continuous (fun w => m + a • w) := by fun_prop
    exact (Measurable.ite (measurableSet_le (M.V_smooth.continuous.comp h).measurable
      measurable_const) (M.p_smooth.continuous.comp h).measurable
      measurable_const).aestronglyMeasurable
  have hdom : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ᵐ w ∂volume, ‖meshDensity M m a w‖ ≤ b w := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
      with a ha ha'
    have ha0 : 0 < a := ha
    refine ae_of_all _ fun w => ?_
    unfold meshDensity
    split
    · rename_i hw
      have h := (M.potential_quadratic_lowerBound hm (m + a • w)).trans hw
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ha0,mul_pow] at h
      have hw' : ‖w‖ ≤ K := by
        apply (le_sqrt (norm_nonneg _) (by positivity)).mpr
        rw [le_div_iff₀' hB]
        apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha0)
        linarith only [h]
      have hx : m + a • w ∈ closedBall m K := by
        rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
          abs_of_pos ha0]
        exact (mul_le_of_le_one_left (norm_nonneg _) ha'.le).trans hw'
      rw [Real.norm_eq_abs,abs_of_pos (M.p_pos _),show b w = |P| from
        Set.indicator_of_mem (mem_closedBall_zero_iff.mpr hw') _]
      exact (hP (mem_image_of_mem _ hx)).trans (le_abs_self _)
    · rw [norm_zero]
      exact Set.indicator_nonneg (fun _ _ => abs_nonneg _) _
  have hlim : ∀ᵐ w ∂volume, Tendsto (fun a => meshDensity M m a w) (𝓝[>] 0) (𝓝 (g w)) := by
    have hne : ∀ᵐ w ∂volume, meshPolarForm M m w ≠ 4 := by
      simpa only [ae_iff,not_not] using meshHessian_zero_shell M m
    filter_upwards [hne] with w hw
    simpa [g,S,Set.indicator] using meshDensity_limit M hm hw
  have hh := tendsto_integral_filter_of_dominated_convergence b
    (Eventually.of_forall hmeas) hdom hb hlim
  rw [hg] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact meshDensity_integral M m ha

theorem meshPeak_ellipsoid (hm : M.V m = 0) :
    MeshPeak M (peakExponent M) ((meshEllipsoidMass M m)^(-peakExponent M)) :=
  meshPeak_of_sublevel M (meshEllipsoidMass_pos M m) (mesh_sublevel_ellipsoid M hm)

end ParticleReview.Shrinking
