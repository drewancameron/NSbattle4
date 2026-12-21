module

public import PolarSublevel
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Adaptation B. Local potential and prior mass of balls

The model supplies a global quadratic lower bound. For the upper bound
we only need differentiability of its first derivative at the minimum.
The prior mass bounds use continuity and positivity at the centre. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter NestedSampling
open scoped Topology
namespace ParticleReview
variable {d : ℕ} (M : Model d)

/-- Uniform quadratic upper bound on a neighbourhood of the minimum. -/
theorem scalePotential_upper {m : Point d} (hm : M.V m = 0) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ x, ‖x - m‖ < ε → M.V x ≤ C * ‖x - m‖ ^ 2 := by
  have hd := (M.V_smooth.fderiv_right (m := 1) (by decide)).differentiable (by decide) m
  obtain ⟨C,hC,h⟩ := hd.isBigO_sub.exists_pos
  obtain ⟨ε,hε,hb⟩ := Metric.eventually_nhds_iff.mp h.bound
  refine ⟨C,ε,hC,hε,?_⟩
  intro x hx
  let w := x - m
  have hc : Continuous (M.rayPotential m w) :=
    continuous_iff_continuousAt.mpr fun t => (M.hasDerivAt_rayPotential m w t).continuousAt
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (M.rayPotential m w)
    (fun t => fderiv ℝ M.V (m + t • w) w) zero_lt_one hc.continuousOn
    (fun t _ => M.hasDerivAt_rayPotential m w t)
  have hdist : ‖m + t • w - m‖ ≤ ‖w‖ := by
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
  have hD := hb (y := m + t • w) (by rw [dist_eq_norm]; exact hdist.trans_lt hx)
  rw [M.fderiv_potential_eq_zero_at_min hm,sub_zero] at hD
  have he' : fderiv ℝ M.V (m + t • w) w = M.V x := by
    simpa [Model.rayPotential,hm,w,add_comm m] using he
  calc
    _ ≤ ‖fderiv ℝ M.V (m + t • w) w‖ := by rw [he',Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ ‖fderiv ℝ M.V (m + t • w)‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ C * ‖w‖ * ‖w‖ := mul_le_mul_of_nonneg_right
      (hD.trans (mul_le_mul_of_nonneg_left hdist hC.le)) (norm_nonneg _)
    _ = _ := by rw [mul_assoc,← sq]

/-- Two positive constants compare prior ball masses with radius to the
physical dimension. The centre need not be a minimum. -/
theorem scalePrior_ball (m : Point d) :
    ∃ c C ε : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε ∧ ∀ R : ℝ, 0 < R → R < ε →
      M.prior.real (ball m R) ∈ Icc (c * R ^ d) (C * R ^ d) := by
  let a := M.p m / 2
  let b := M.p m + 1
  have ha : 0 < a := half_pos (M.p_pos m)
  have hb : 0 < b := add_pos (M.p_pos m) zero_lt_one
  have hi : Ioo a b ∈ 𝓝 (M.p m) :=
    Ioo_mem_nhds (half_lt_self (M.p_pos m)) (lt_add_one _)
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp
    (M.p_smooth.continuous.continuousAt.eventually (eventually_mem_set.mpr hi))
  let v := volume.real (ball (0 : Point d) 1)
  have hv : 0 < v := ENNReal.toReal_pos
    (isOpen_ball.measure_pos volume (nonempty_ball.mpr zero_lt_one)).ne' measure_ball_lt_top.ne
  refine ⟨a*v,b*v,ε,mul_pos ha hv,mul_pos hb hv,hε,?_⟩
  intro R hR hRε
  have hvol : volume.real (ball m R) = v * R ^ d := by
    rw [measureReal_def,Measure.addHaar_ball_of_pos volume _ hR,
      finrank_euclideanSpace_fin,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hR.le _),
      mul_comm]
    rfl
  have hp (y) (hy : y ∈ ball m R) : M.p y ∈ Ioo a b :=
    he ((mem_ball.mp hy).trans hRε)
  have hπ : M.prior.real (ball m R) = ∫ y in ball m R, M.p y := by
    change (volume.withDensity (fun y => ENNReal.ofReal (M.p y))).real (ball m R) = _
    rw [withDensity_real_apply _ measurableSet_ball,integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun y => (M.p_pos y).le) M.p_smooth.continuous.aestronglyMeasurable]
  have hh : IntegrableOn (fun _ => b) (ball m R) volume :=
    integrableOn_const measure_ball_lt_top.ne
  rw [hπ]
  constructor
  · rw [mul_assoc,← hvol]
    exact setIntegral_ge_of_const_le_real measurableSet_ball measure_ball_lt_top.ne
      (fun y hy => (hp y hy).1.le) M.integrable_priorDensity.integrableOn
  · have hu := setIntegral_mono_on M.integrable_priorDensity.integrableOn hh
      measurableSet_ball (fun y hy => (hp y hy).2.le)
    rw [setIntegral_const,smul_eq_mul,hvol,mul_comm,← mul_assoc] at hu
    exact hu

end ParticleReview
