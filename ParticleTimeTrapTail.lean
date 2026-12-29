module

public import ParticleTimeTrapFamily
public import ParticleTimeMomentPrior
import all ParticleTimeTrapDensity
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # The prior tail of minus log likelihood for the ridge family

The prior has a finite exponential moment of the squared norm. Thus
the tail at exp(u²) is exponentially small in u. The lower bound on
the outer box precludes a polynomial tail in the original threshold.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Real NestedSampling
namespace ParticleReview.Shrinking

private theorem trapDensity_exp :
    Integrable (fun x => exp (‖x‖^2/2) * trapDensity x) volume := by
  rw [← trapCoordinates_preserving.integrable_comp_emb trapCoordinates.measurableEmbedding]
  have h : Integrable (fun x : ℝ => exp (x^2/2) * exp (-(x^2))) volume := by
    refine (integrable_exp_neg_mul_sq (b := 1/2) (by norm_num)).congr (ae_of_all _ fun x => ?_)
    dsimp only
    rw [← exp_add]
    congr 1
    ring
  have hi := trap_product (f := fun t => exp (t^2/2)) (g := fun y => exp (-(1/2)*y^2))
    (by fun_prop) (by fun_prop) h (integrable_exp_neg_mul_sq (by norm_num))
  have hm : Measurable (fun x => exp (‖x‖^2/2) * trapDensity x) :=
    (by fun_prop : Measurable (fun x : Point 2 => exp (‖x‖^2/2))).mul
      trapDensity_smooth.continuous.measurable
  refine hi.mono' (hm.comp trapCoordinates.measurable).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  let y := exp (z.1^2)*trapHeight z.1*z.2
  have hs : 1 ≤ exp (z.1^2)*trapHeight z.1 :=
    one_le_mul_of_one_le_of_one_le (one_le_exp (sq_nonneg _)) (one_le_exp (by positivity))
  have hb : z.2^2 ≤ y^2 := by
    unfold y
    rw [mul_pow]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hs)
  rw [Function.comp_apply,Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (trapDensity_pos _).le)]
  simp only [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Real.norm_eq_abs,sq_abs,
    trapDensity,trapCoordinates_fst,trapCoordinates_snd]
  change exp ((z.1^2 + z.2^2)/2) * (trapHeight z.1 * exp (-(y^2))) ≤
    exp (z.1^2/2) * trapHeight z.1 * exp (-(1/2)*y^2)
  rw [mul_left_comm, mul_comm (exp (z.1^2/2)),mul_assoc,← exp_add,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hb])) (trapHeight_pos _).le

theorem trapModel_exp :
    Integrable (fun x => exp (‖x‖^2/2)) trapModel.prior := by
  change Integrable (fun x : Point 2 => exp (‖x‖^2/2))
    (volume.withDensity (fun x => ENNReal.ofReal (trapModel.p x)))
  rw [integrable_withDensity_iff_integrable_smul'
    trapModel.p_smooth.continuous.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine (trapDensity_exp.const_mul trapNorm).congr (ae_of_all _ fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (trapModel.p_pos x).le,smul_eq_mul]
  change _ = trapNorm * trapDensity x * exp (‖x‖^2/2)
  ring

variable {k : ℕ} (hk : 0 < k)

private theorem trapFamily_log_le (x : Point 2) :
    |log ((trapFamily hk).likelihood x)| ≤ ‖x‖^2/2 + exp ((x 0)^4) := by
  have h := (trapPowerV_bounds hk x).2
  rw [Model.likelihood, log_exp, abs_neg, abs_of_nonneg
    (rpow_nonneg (div_nonneg ((trapFamily hk).V_nonneg x) zero_le_two) _)]
  refine h.trans ?_
  rw [trapV]
  linarith

private theorem trapFamily_norm_ge {u : ℝ} (hu : 2 ≤ u) (x : Point 2)
    (hx : exp (u^2) ≤ |log ((trapFamily hk).likelihood x)|) :
    exp (u/4) ≤ exp (‖x‖^2/2) := by
  rw [exp_le_exp]
  by_contra! hn
  have hc : (x 0)^2 ≤ ‖x‖^2 := by
    simp only [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Real.norm_eq_abs,sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have h₁ : exp ((x 0)^4) ≤ exp (u^2/4) := by
    rw [exp_le_exp]
    nlinarith only [pow_le_pow_left₀ (sq_nonneg (x 0))
      (show (x 0)^2 ≤ u/2 by linarith only [hc,hn]) 2]
  have h₂ : ‖x‖^2/2 ≤ exp (u^2/4) := by nlinarith only [hn,hu,add_one_le_exp (u^2/4)]
  have h₃ : 2 * exp (u^2/4) < exp (u^2) := by
    have ht : 2 < exp (u^2 - u^2/4) := by nlinarith only [hu,add_one_le_exp (u^2 - u^2/4)]
    rwa [exp_sub,lt_div_iff₀ (exp_pos _)] at ht
  linarith only [hx,trapFamily_log_le hk x,h₁,h₂,h₃]

theorem trapFamily_log_tail :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ u : ℝ in atTop,
      (trapFamily hk).prior.real {x | exp (u^2) ≤ |log ((trapFamily hk).likelihood x)|} ≤
        exp (-a*u) := by
  let f := fun x : Point 2 => exp (‖x‖^2/2)
  let C := ∫ x, f x ∂trapModel.prior
  refine ⟨1/8,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (8*C)] with u hu hC
  have hm := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun x => (exp_pos _ : 0 < f x).le) trapModel_exp (exp (u/4))
  rw [trapFamily_prior]
  refine (measureReal_mono (fun x hx => trapFamily_norm_ge hk hu x hx)).trans ?_
  apply (mul_le_mul_iff_right₀ (exp_pos (u/4))).mp
  refine hm.trans ?_
  rw [← exp_add]
  exact le_trans (by change C ≤ _; linarith only [hC]) (add_one_le_exp _)

/-- No polynomial upper tail in the minus-log threshold is possible. -/
theorem trapFamily_not_priorLogTail : ¬ PriorLogTail (trapFamily hk) := by
  rintro ⟨a,C,ha,_,h⟩
  obtain ⟨s,hm,hs,hC,ha'⟩ := ((trapFamily_mass hk).and
    ((eventually_ge_atTop (17:ℝ)).and ((eventually_ge_atTop C).and
    (eventually_ge_atTop (11/a))))).exists
  have hsub : trapBox s ⊆ {x | exp (s^4) ≤ |log ((trapFamily hk).likelihood x)|} := by
    intro x hx
    have he := Real.log_le_log (show 0 < (trapFamily hk).likelihood x from exp_pos _)
      (trapFamily_outer hk hs x hx)
    rw [log_exp] at he
    exact le_trans (show exp (s^4) ≤ -log ((trapFamily hk).likelihood x) by linarith only [he])
      (neg_le_abs _)
  have hu := hm.trans ((measureReal_mono hsub).trans (h (exp (s^4)) (one_le_exp (by positivity))))
  rw [rpow_def_of_pos (exp_pos _), log_exp,le_div_iff₀ (exp_pos _),← exp_add] at hu
  have hs₂ : s ≤ s^2 := by nlinarith only [hs]
  have h₁ := (div_le_iff₀ ha).mp (ha'.trans hs₂)
  have h₂ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg s)
  nlinarith only [h₂,hs₂,hC,(add_one_le_exp _).trans hu]

end ParticleReview.Shrinking
