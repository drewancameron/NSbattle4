module

public import ParticleTimeTravelScales
public import ParticleTimeTravelMotionRaw

/-! # A common allowance for the ordinary epoch errors

The visit estimate uses the same radius as the motion estimate.
Its two terms decay together since bR² + R is eventually at most N.
The two count errors include a union over all the midpoint labels.
-/

@[expose] public section
noncomputable section
open Real Filter Topology MeasureTheory NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

theorem time_travel_proposal_tail :
    ∀ᶠ n in atTop, M.proposal.real {g | timeTravelRadius M.T n ≤ ‖g‖} ≤
      (1/log (population n))/4 := by
  let I := ∫ g, exp ‖g‖ ∂M.proposal
  filter_upwards [time_travel_log_power (4*I) 1,time_travel_radius_log M.T,
    time_travel_log_large 1] with n hn hr hl
  let R := timeTravelRadius M.T n
  have hN : 0 < population n := by unfold population; positivity
  have hlog := zero_lt_one.trans_le hl
  have he : population n ≤ exp R := by
    rw [← log_le_iff_le_exp hN]
    linarith only [hr,hl]
  have h := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun g => (exp_pos _).le) (time_motion_gaussian M) (exp R)
  apply (mul_le_mul_iff_right₀ (exp_pos R)).mp
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (exp_pos R).le).trans
    (h.trans ?_)
  · exact fun g hg => exp_le_exp.mpr hg
  change I ≤ _
  rw [← mul_div_assoc,← mul_div_assoc,mul_one,le_div_iff₀ (by norm_num),le_div_iff₀ hlog]
  rw [pow_one] at hn
  linarith only [hn,he]

private theorem radius_exp_small (T : ℕ) :
    Tendsto (fun n => exp (-(timeTravelRadius T n)/2)) atTop (𝓝 0) := by
  have ht : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_log_atTop.comp ht)))
    (Eventually.of_forall fun _ => (exp_pos _).le) ?_
  filter_upwards [time_travel_radius_log T,time_travel_log_large 1] with n hr hl
  exact exp_le_exp.mpr (show -(timeTravelRadius T n)/2 ≤ -log (population n) by
    linarith only [hr,hl])

private theorem travel_errors_small (T : ℕ) (c : ℝ) :
    ∀ᶠ n in atTop, let N := population n
      (exp 1-1) * ((2*(1+c)+1)*exp (-(timeTravelRadius T n)/2) +
        N*exp (-(log N)^2/3) + N^2*exp (-(log N)^2/6)) ≤ exp (1/4)-1 := by
  have ht : Tendsto (fun n => (exp 1-1) * ((2*(1+c)+1)*exp (-(timeTravelRadius T n)/2) +
      population n*exp (-(log (population n))^2/3) +
      population n^2*exp (-(log (population n))^2/6))) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero,pow_one] using
      ((((radius_exp_small T).const_mul (2*(1+c)+1)).add
        (time_travel_count_rate 1 (by norm_num : (0:ℝ)<3))).add
        (time_travel_count_rate 2 (by norm_num : (0:ℝ)<6))).const_mul (exp 1-1)
  exact ht.eventually_le_const (sub_pos.mpr (one_lt_exp_iff.mpr (by norm_num)))

private theorem travel_exponent_limit (T : ℕ) {b : ℝ} (_hb : 0 < b) :
    ∀ᶠ n in atTop, b * timeTravelRadius T n ^ 2 + timeTravelRadius T n ≤ population n := by
  filter_upwards [time_travel_log_power (b+1) ((T+4)*2),time_travel_log_large 1] with n hn hl
  have h : 1 ≤ timeTravelRadius T n := one_le_pow₀ hl
  rw [pow_mul] at hn
  change (b+1) * timeTravelRadius T n^2 ≤ _ at hn
  nlinarith only [hn,h]

private theorem travel_exp_bound (T : ℕ) {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ n in atTop, population n * exp (C * ((2*timeTravelHalf T n : ℕ):ℝ) / population n) ≤
      exp (timeTravelRadius T n / 2) := by
  filter_upwards [time_travel_radius_growth T hc,time_travel_radius_log T] with n hg hl
  have hN : 0 < population n := by unfold population; positivity
  exact (show population n * exp (C * ((2*timeTravelHalf T n : ℕ):ℝ) / population n) =
      exp (log (population n) + C * ((2*timeTravelHalf T n : ℕ):ℝ) / population n)
      by rw [exp_add,exp_log hN]).trans_le (exp_le_exp.mpr (by linarith only [hg,hl]))

/-- Conditional motion, raw proposal and ordinary failure constants in
the form used by the prefix estimate. The threshold on the one-step
accepted mass is exp(-N). -/
theorem time_travel_errors {C c b : ℝ} (hC : 0 < C) (hc : 0 < c) (hb : 0 < b) :
    ∀ᶠ n in atTop, let N := population n
      let R := timeTravelRadius M.T n
      let k := 2*timeTravelHalf M.T n
      N*exp (2*timeMotionCost M*k/N) ≤ exp R ∧
      M.proposal.real {g | R ≤ ‖g‖} ≤ (1/log N)/4 ∧
      (exp 1-1)*(2*N*exp (C*k/N)*(exp (-R) + c*exp (b*R^2)*exp (-N)) +
        N*exp (2*timeMotionCost M*k/N)*exp (-R) +
        N*exp (-(log N)^2/3) + N^2*exp (-(log N)^2/6)) ≤ exp (1/4)-1 := by
  have hcost := timeMotionCost_pos M
  filter_upwards [time_travel_proposal_tail M,travel_errors_small M.T c,
    travel_exponent_limit M.T hb,travel_exp_bound M.T hC.le,
    travel_exp_bound M.T (by positivity : 0 ≤ 2*timeMotionCost M)] with n htail he hs hv hm
  let N := population n
  let R := timeTravelRadius M.T n
  let k := 2*timeTravelHalf M.T n
  have hR : 0 < R := timeTravelRadius_pos M.T n
  have hdecay : exp (R/2) * exp (-R) = exp (-R/2) := by
    rw [← exp_add]
    congr 1
    ring
  have hh : exp (-R) + c*exp (b*R^2)*exp (-N) ≤ (1+c)*exp (-R) := by
    rw [add_mul,one_mul,mul_assoc,← exp_add]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (show b*R^2 + -N ≤ -R by linarith only [hs])) hc.le)
  have hvisit : 2*N*exp (C*k/N) * (exp (-R) + c*exp (b*R^2)*exp (-N)) ≤
      2*(1+c)*exp (-R/2) := by
    rw [mul_assoc 2 N]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2))
      hh (by positivity) (by positivity)).trans_eq ?_
    rw [← hdecay]
    ring
  have hmotion : N*exp (2*timeMotionCost M*k/N)*exp (-R) ≤ exp (-R/2) :=
    (mul_le_mul_of_nonneg_right hm (exp_pos _).le).trans_eq hdecay
  refine ⟨hm.trans (exp_le_exp.mpr (by linarith only [hR])),htail,le_trans ?_ he⟩
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (one_le_exp zero_le_one))
  exact add_le_add (add_le_add (by linarith only [hvisit,hmotion]) le_rfl) le_rfl

end ParticleReview.Shrinking
