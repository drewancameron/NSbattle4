module

public import ParticleTimeVolumeGauge
import ParticleAdaptiveOracle
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Geometric conditions for the initial volume tail

For bounded eccentricity the volume above a point grows polynomially
with its distance from the centre. The spatial second moment in Model
therefore gives the required prior tail even for a radial potential
of arbitrarily fast growth.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Filter Topology NestedSampling Metric
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

/-- A positive moment of the volume suffices for every polynomial
prefactor at the exponential threshold. -/
theorem timeVolume_tail_of_moment {q p : ℝ} (hp : 0 < p)
    (hi : Integrable (fun x => (timeVolume M x)^p) M.prior) :
    Tendsto (fun n => (population n)^q *
      M.prior.real {x | exp (population n) ≤ timeVolume M x}) atTop (𝓝 0) := by
  let f x := (timeVolume M x)^p
  let C := ∫ x, f x ∂M.prior
  have hn (x) : 0 ≤ f x := rpow_nonneg (timeVolume_nonneg M x) _
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero q p hp).comp hN).mul_const C
  rw [zero_mul] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun n => by unfold population; positivity) ?_
  filter_upwards with n
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hn) hi ((exp (population n))^p)
  have h : M.prior.real {x | exp (population n) ≤ timeVolume M x} ≤
      C / (exp (population n))^p :=
    (measureReal_mono (fun _ hx => rpow_le_rpow (exp_pos _).le hx hp.le)).trans
      ((le_div_iff₀' (by positivity)).mpr hm)
  refine (mul_le_mul_of_nonneg_left h (by unfold population; positivity :
    0 ≤ (population n)^q)).trans_eq ?_
  simp only [Function.comp_apply,← exp_mul,neg_mul,exp_neg,div_eq_mul_inv]
  rw [mul_comm (population n) p]
  ring

/-- Polynomial growth of the volume gives an integrable positive
power by the second moment already assumed of the prior. -/
theorem timeVolume_tail_of_growth {q : ℝ}
    (h : ∃ C s : ℝ, 0 < C ∧ 0 < s ∧ ∀ x, timeVolume M x ≤ C*(1+‖x‖^2)^s) :
    Tendsto (fun n => (population n)^q *
      M.prior.real {x | exp (population n) ≤ timeVolume M x}) atTop (𝓝 0) := by
  obtain ⟨C,s,hC,hs,hg⟩ := h
  apply timeVolume_tail_of_moment M (inv_pos.mpr hs)
  have hi := ((integrable_const (μ := M.prior) (1:ℝ)).add
    (oraclePrior_secondMoment M)).const_mul (C^s⁻¹)
  refine hi.mono' (((measurable_timeVolume M).pow_const s⁻¹).aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg (timeVolume_nonneg M x) _)]
  refine (rpow_le_rpow (timeVolume_nonneg M x) (hg x) (inv_pos.mpr hs).le).trans_eq ?_
  rw [mul_rpow hC.le (by positivity),← rpow_mul (by positivity),mul_inv_cancel₀ hs.ne',rpow_one]
  rfl

/-- A polynomial bound on the radius of every strict sublevel
allows the centres of the enclosing balls to vary with the point. -/
theorem timeVolume_growth_of_radius {A p : ℝ} (hA : 0 < A) (hp : 0 < p)
    (h : ∀ z, ∃ x : Point d, ∀ y, M.V y < M.V z → ‖y-x‖ ≤ A*(1+‖z‖^2)^p) :
    ∃ C s : ℝ, 0 < C ∧ 0 < s ∧ ∀ z, timeVolume M z ≤ C*(1+‖z‖^2)^s := by
  let w := volume.real (ball (0 : Point d) 1)
  have hw : 0 ≤ w := measureReal_nonneg
  have hd : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) M.dim
  refine ⟨A^d * w + 1, p*d, by positivity, by positivity, fun z => ?_⟩
  obtain ⟨x,hx⟩ := h z
  let r := A*(1+‖z‖^2)^p
  have hr : 0 < r := by unfold r; positivity
  have hsub : {y | M.likelihood z < M.likelihood y} ⊆ closedBall x r := by
    intro y hy
    rw [Set.mem_ofPred_eq,M.likelihood_lt_iff_mass_lt,M.mass_lt_iff_potential_lt] at hy
    rw [mem_closedBall,dist_eq_norm]
    exact hx y hy
  refine (measureReal_mono hsub measure_closedBall_lt_top.ne).trans ?_
  rw [Measure.addHaar_real_closedBall volume x hr.le,finrank_euclideanSpace_fin]
  change (A * (1+‖z‖^2)^p)^d * w ≤ _
  rw [mul_pow,rpow_mul (by positivity),rpow_natCast,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

/-- A common ratio between outer and inner radii controls every strict
sublevel regardless of the rate at which the potential increases. -/
theorem timeVolume_growth_of_eccentricity {x : Point d} {k : ℝ} (hk : 0 < k)
    (h : ∀ y z, M.V y < M.V z → ‖y-x‖ ≤ k * ‖z-x‖) :
    ∃ C s : ℝ, 0 < C ∧ 0 < s ∧ ∀ y, timeVolume M y ≤ C*(1+‖y‖^2)^s := by
  refine timeVolume_growth_of_radius M (show 0 < k*(1+‖x‖) by positivity) one_pos
    (fun z => ⟨x,fun y hy => (h y z hy).trans ?_⟩)
  rw [Real.rpow_one,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hk.le
  refine (norm_sub_le z x).trans ?_
  nlinarith only [sq_nonneg (‖z‖-1/2), mul_nonneg (norm_nonneg x) (sq_nonneg ‖z‖)]

/-- In particular every potential nondecreasing in distance from a
fixed point satisfies the volume growth bound. -/
theorem timeVolume_growth_of_radial {x : Point d}
    (h : ∀ y z, ‖y-x‖ ≤ ‖z-x‖ → M.V y ≤ M.V z) :
    ∃ C s : ℝ, 0 < C ∧ 0 < s ∧ ∀ y, timeVolume M y ≤ C*(1+‖y‖^2)^s := by
  apply timeVolume_growth_of_eccentricity M (x := x) one_pos
  intro y z hy
  rw [one_mul]
  exact le_of_not_gt fun he => hy.not_ge (h z y he.le)

end ParticleReview.Shrinking
