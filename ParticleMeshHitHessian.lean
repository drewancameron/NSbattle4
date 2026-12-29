module

public import ParticleMeshHitPeak
public import ParticleMeshRadius
public import ParticleMeshPolar

/-! # The limiting ellipsoid of a rescaled potential sublevel -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Real Topology NestedSampling Set Metric
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {m : Point d}

theorem meshHessian_continuous (m : Point d) : Continuous (meshPolarForm M m) :=
  continuous_meshForm M m

theorem meshHessian_zero_shell (m : Point d) :
    volume {w : Point d | meshPolarForm M m w = 4} = 0 := by
  classical
  let : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr M.dim
  let S := {w : Point d | meshPolarForm M m w = 4}
  have hs : MeasurableSet S := measurableSet_eq_fun
    (meshHessian_continuous M m).measurable measurable_const
  have hB := M.hessianLowerBound_pos
  have hbound : S ⊆ closedBall 0 (sqrt (4/M.hessianLowerBound)) := by
    intro w hw
    rw [mem_closedBall_zero_iff]
    exact (le_sqrt (norm_nonneg _) (by positivity)).mpr
      ((le_div_iff₀' hB).mpr ((M.hessian.choose_spec.2 m w).trans_eq hw))
  have hfin : volume S ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hbound) measure_closedBall_lt_top).ne
  let f := S.indicator fun _ => (1:ℝ)
  have hi : Integrable f volume := (integrable_indicator_iff hs).mpr (integrableOn_const hfin)
  have he : (∫ w, f w) = 0 := by
    rw [Model.integral_eq_integral_sphere f hi]
    apply integral_eq_zero_of_ae
    refine ae_of_all _ fun w => ?_
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      (ae_restrict_of_ae (μ := volume) (s := Ioi (0:ℝ))
        (show ∀ᵐ a : ℝ ∂volume, a ≠ sqrt (4 / meshPolarForm M m w.val) by
          simp [ae_iff]))] with a ha hn
    have h : a • w.val ∉ S := by
      intro hw
      apply hn
      change meshPolarForm M m (a • w.val) = 4 at hw
      unfold meshPolarForm at hw
      simp only [map_smul,smul_apply,smul_eq_mul] at hw
      have hh : 0 < meshPolarForm M m w.val :=
        (mul_pos hB (sq_pos_of_pos (by rw [mem_sphere_zero_iff_norm.mp w.property]; norm_num))).trans_le
          (M.hessian.choose_spec.2 m w.val)
      rw [← Real.sqrt_sq (show 0 ≤ a from ha.le), (show a^2 = 4 / meshPolarForm M m w.val from
        (eq_div_iff hh.ne').mpr (by unfold meshPolarForm; linarith only [hw]))]
    simp [f,h]
  rw [show f = S.indicator (fun _ => (1:ℝ)) from rfl, integral_indicator hs,setIntegral_const,
    smul_eq_mul,mul_one] at he
  exact (ENNReal.toReal_eq_zero_iff _).mp he |>.resolve_right hfin

end ParticleReview.Shrinking
