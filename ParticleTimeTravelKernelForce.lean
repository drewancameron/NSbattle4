module

public import ParticleTimeTravelKernelStrip
public import ParticleTimeTravelMotionLower
import all KernelComparison
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! # Forcing a birth into a set of positive accepted mass

Truncate the target to a ball around the seed. After entering this
part of the target, each raw proposal back into it keeps the walk in
the target, whether the proposal is accepted or rejected. The loss in
negative log probability is at most a constant factor at high levels.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric Real Filter NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {A B : Set (Point d)}

private theorem travel_stay (hA : MeasurableSet A) (hB : B ⊆ A) {b : ℝ} (hb : 0 < b)
    (hp : ∀ y ∈ B, b ≤ M.proposal.real {e | y+e ∈ B}) (r : ℝ) (j : ℕ) :
    ∀ y ∈ B, b^j ≤ (attemptTest M r)^[j] (A.indicator (fun _ => 1)) y := by
  let f := A.indicator (fun _ => (1:ℝ))
  have hf : Measurable f := measurable_const.indicator hA
  have bf (y) : |f y| ≤ 1 := by by_cases h : y ∈ A <;> simp [f,h]
  have hn (k : ℕ) : 0 ≤ (attemptTest M r)^[k] f := by
    induction k with
    | zero => exact fun y => indicator_nonneg (fun _ _ => zero_le_one) y
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact attemptTest_nonneg M r ih
  induction j with
  | zero =>
    intro y hy
    rw [pow_zero,Function.iterate_zero_apply,indicator_of_mem (hB hy)]
  | succ j ih =>
    intro y hy
    let g := (attemptTest M r)^[j] f
    have hg : 0 ≤ g := hn j
    have hi := integrable_attemptPayoff M r (measurable_iterate_attemptTest M r j hf)
      (abs_iterate_attemptTest_le M r j bf) y
    have hn' (e) : 0 ≤ attemptPayoff M r g (y,e) := by
      have ha := massAcceptance_mem_Icc M r y (y+e)
      exact add_nonneg (mul_nonneg ha.1 (hg _)) (mul_nonneg (sub_nonneg.mpr ha.2) (hg _))
    rw [pow_succ,Function.iterate_succ_apply',attemptTest_eq_integral]
    refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hn') hi (b^j))
    refine mul_le_mul_of_nonneg_left ((hp y hy).trans (measureReal_mono ?_)) (by positivity)
    intro e he
    let a := massAcceptance M r y (y+e)
    have ha : a ∈ Icc (0:ℝ) 1 := massAcceptance_mem_Icc ..
    change b^j ≤ a*g (y+e) + (1-a)*g y
    calc
      b^j = a*b^j + (1-a)*b^j := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (ih _ he) ha.1)
        (mul_le_mul_of_nonneg_left (ih _ hy) (sub_nonneg.mpr ha.2))

private theorem travel_force_ball :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {R η : ℝ}, 0 < R → 0 < η →
      M.proposal.real {g | R ≤ ‖g‖} ≤ η/2 →
      ∀ (x z : Point d) (A : Set (Point d)), MeasurableSet A →
      (∀ y ∈ A, M.likelihood z < M.likelihood y) → η ≤ timeTravelAccept M x A →
      (c * exp (-(C*R^2)) * η)^(M.T-1) * (η/2) ≤
        replacementTest M (M.mass z) (A.indicator (fun _ => 1)) x := by
  obtain ⟨c,C,hc,hC,hg⟩ := time_motion_lower M
  have hQ := timeTravelPeak_pos M
  refine ⟨c/(2*timeTravelPeak M),4*C,by positivity,by positivity,?_⟩
  intro R η hR hη ht x z A hA hcut ha
  let B := A ∩ ball x R
  let S := {y | R ≤ ‖y-x‖}
  have hB : MeasurableSet B := hA.inter measurableSet_ball
  have hf : volume B ≠ ⊤ := measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne
  have hS : MeasurableSet S := measurableSet_le measurable_const
    (measurable_id.sub measurable_const).norm
  have hu : A ⊆ B ∪ S := by
    intro y hy
    rcases lt_or_ge ‖y-x‖ R with h|h
    · exact Or.inl ⟨hy,by simpa [mem_ball,dist_eq_norm]⟩
    exact Or.inr h
  have hmass : η/2 ≤ timeTravelAccept M x B := by
    have he : timeTravelAccept M x S ≤ η/2 :=
      (timeTravelAccept_le_proposal M x hS).trans (by simpa [S] using ht)
    linarith only [ha,he,timeTravelAccept_cover M x hA hB hS hu]
  have hvol : η/(2*timeTravelPeak M) ≤ volume.real B := by
    rw [div_le_iff₀ (by positivity)]
    have hb : timeTravelAccept M x B ≤ timeTravelPeak M * volume.real B :=
      timeTravelAccept_le_volume M x hB hf
    linarith only [hmass,hb]
  let b := c/(2*timeTravelPeak M) * exp (-(4*C*R^2)) * η
  have hb : 0 < b := by unfold b; positivity
  have hp (y : Point d) (hy : y ∈ B) : b ≤ M.proposal.real {g | y+g ∈ B} := by
    let f := B.indicator (fun _ => (1:ℝ))
    have hm : Measurable f := measurable_const.indicator hB
    have hi : Integrable f volume := (integrable_indicator_iff hB).mpr (integrableOn_const hf)
    have hs (w : Point d) (hw : 2*R < ‖w-y‖) : f w = 0 := by
      apply indicator_of_notMem
      intro h
      have h₁ := mem_ball.mp (show w ∈ ball x R from h.2)
      have h₂ := mem_ball.mp hy.2
      rw [dist_eq_norm] at h₁ h₂
      rw [norm_sub_rev] at h₂
      exact hw.not_ge ((norm_sub_le_norm_sub_add_norm_sub w x y).trans
        (by rw [two_mul]; exact add_le_add h₁.le h₂.le))
    have h₁ := hg y (2*R) (by positivity) f hm (fun _ => indicator_nonneg
      (fun _ _ => zero_le_one) _) hi hs
    have h₂ : (∫ g, f (y+g) ∂M.proposal) = M.proposal.real {g | y+g ∈ B} := by
      rw [← integral_indicator_one (show MeasurableSet {g | y+g ∈ B} from
        hB.preimage (measurable_const_add y))]
      apply integral_congr_ae
      filter_upwards with g
      by_cases hg : y+g ∈ B <;> simp [f,indicator,hg]
    rw [h₂,show (∫ w, f w) = volume.real B from integral_indicator_one hB] at h₁
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hvol
      (show 0 ≤ c * exp (-(C*(2*R)^2)) by positivity)).trans h₁)
    unfold b
    rw [show C*(2*R)^2 = 4*C*R^2 by ring]
    exact le_of_eq (by ring)
  have h := time_travel_accept_step M hB hA (fun _ hw => hcut _ hw.1) x (M.T-1)
    (travel_stay M hA (show B ⊆ A from inter_subset_left) hb hp (M.mass z) _)
  rw [Nat.sub_add_cancel M.T_pos] at h
  exact (mul_le_mul_of_nonneg_left hmass (pow_nonneg hb.le (M.T-1))).trans h

private theorem travel_force_tail :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ t : ℝ in atTop,
      M.proposal.real {g | √(2*t/a) ≤ ‖g‖} ≤ exp (-t)/2 := by
  have : IsGaussian M.proposal := by
    unfold Model.proposal SamplerData.proposal
    infer_instance
  obtain ⟨a,ha,hi⟩ := IsGaussian.exists_integrable_exp_sq M.proposal
  let J := ∫ g, exp (a * ‖g‖^2) ∂M.proposal
  refine ⟨a,ha,?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ),tendsto_exp_atTop.eventually_ge_atTop (2*J)]
    with t ht hj
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun g => (exp_pos _).le) hi
    (exp (2*t))
  refine (mul_le_mul_iff_right₀ (exp_pos (2*t))).mp ?_
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (exp_pos _).le).trans
    (h.trans ?_)
  · intro g hg
    apply exp_le_exp.mpr
    exact (div_le_iff₀' ha).mp (sqrt_le_iff.mp hg).2
  · rw [← mul_div_assoc,← exp_add,show 2*t + -t = t by ring,le_div_iff₀ (by norm_num),mul_comm]
    exact hj

/-- Accepted mass at least exp(-t) into a Borel target strictly above
the deletion score forces an actual T-attempt birth there at cost at
most D*t in negative log probability. D is uniform in all locations. -/
theorem time_travel_kernel_force :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ t : ℝ in atTop,
      ∀ (x z : Point d) (A : Set (Point d)), MeasurableSet A →
        (∀ y ∈ A, M.likelihood z < M.likelihood y) →
        exp (-t) ≤ timeTravelAccept M x A →
        exp (-(D*t)) ≤ replacementTest M (M.mass z) (A.indicator (fun _ => 1)) x := by
  obtain ⟨c,C,hc,hC,h⟩ := travel_force_ball M
  obtain ⟨a,ha,ht⟩ := travel_force_tail M
  let D := 2 + C*2/a
  refine ⟨(M.T-1:ℕ)*D+2,by unfold D; positivity,?_⟩
  filter_upwards [ht,eventually_gt_atTop (0:ℝ),tendsto_exp_atTop.eventually_ge_atTop 2,
    (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).eventually (gt_mem_nhds hc)]
    with t htail ht' ht₂ hc'
  intro x z A hA hz hx
  have hb : exp (-(D*t)) ≤ c * exp (-(C*√(2*t/a)^2)) * exp (-t) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show exp (-t) ≤ c from le_of_lt hc') (exp_pos _).le) (exp_pos _).le)
    rw [sq_sqrt (by positivity),← exp_add,← exp_add]
    congr 1
    unfold D
    ring
  have he : exp (-(2*t)) ≤ exp (-t)/2 := by
    rw [le_div_iff₀ (by norm_num)]
    refine (mul_le_mul_of_nonneg_left ht₂ (exp_pos _).le).trans_eq ?_
    rw [← exp_add]
    congr 1
    ring
  refine le_trans ?_ (h (by positivity) (exp_pos _) htail x z A hA hz hx)
  refine le_trans (le_of_eq ?_) (mul_le_mul (pow_le_pow_left₀ (exp_pos _).le hb (M.T-1))
    he (exp_pos _).le (by positivity))
  rw [← exp_nat_mul,← exp_add]
  congr 1
  ring

end ParticleReview.Shrinking
