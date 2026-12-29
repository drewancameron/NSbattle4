module

public import Challenge
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.MeasureTheory.Integral.Pi

/-! # Total raw proposal length in one Gaussian birth

Every rejected attempt still contributes its norm. Fernique's theorem
gives an integrable exponential for the entire block of proposals.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

def timeMotionRaw (g : Fin M.T → Point d × ℝ) : ℝ := ∑ i, ‖(g i).1‖

def timeMotionCost : ℝ := (∫ x, exp ‖x‖ ∂M.proposal)^M.T

theorem measurable_timeMotionRaw : Measurable (timeMotionRaw M) :=
  Finset.measurable_fun_sum _ fun i _ => (measurable_pi_apply i).fst.norm

theorem timeMotionRaw_nonneg (g : Fin M.T → Point d × ℝ) : 0 ≤ timeMotionRaw M g :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem time_motion_gaussian : Integrable (fun x => exp ‖x‖) M.proposal := by
  have : IsGaussian M.proposal := by
    unfold Model.proposal SamplerData.proposal
    infer_instance
  obtain ⟨c,hc,hi⟩ := IsGaussian.exists_integrable_exp_sq M.proposal
  refine (hi.const_mul (exp (1/c))).mono_nonneg measurable_norm.exp.aestronglyMeasurable
    (ae_of_all _ fun _ => (exp_pos _).le) (ae_of_all _ fun x => ?_)
  rw [← exp_add,exp_le_exp]
  have hs : 0 ≤ (c * ‖x‖ - 1)^2 := sq_nonneg _
  apply le_of_mul_le_mul_left _ hc
  rw [mul_add,mul_one_div_cancel hc.ne']
  nlinarith only [hs,mul_nonneg hc.le (norm_nonneg x)]

theorem timeMotionCost_pos : 0 < timeMotionCost M := by
  have h : (∫ _ : Point d, (1:ℝ) ∂M.proposal) ≤ ∫ x, exp ‖x‖ ∂M.proposal :=
    integral_mono (integrable_const _) (time_motion_gaussian M) fun x => one_le_exp (norm_nonneg _)
  simp only [integral_const,probReal_univ,one_smul] at h
  exact pow_pos (zero_lt_one.trans_le h) _

theorem integrable_exp_timeMotionRaw :
    Integrable (fun g => exp (timeMotionRaw M g))
      (Measure.pi fun _ : Fin M.T => M.proposal.prod unitDraw) := by
  have hi := (measurePreserving_fst (ν := unitDraw)).integrable_comp_of_integrable
    (time_motion_gaussian M)
  simp only [timeMotionRaw,exp_sum]
  exact Integrable.fintype_prod (f := fun (_ : Fin M.T) (g : Point d × ℝ) => exp ‖g.1‖)
    (μ := fun _ => M.proposal.prod unitDraw) fun _ => hi

theorem integral_exp_timeMotionRaw :
    (∫ g, exp (timeMotionRaw M g) ∂Measure.pi fun _ : Fin M.T => M.proposal.prod unitDraw) =
      timeMotionCost M := by
  simp only [timeMotionRaw,exp_sum]
  rw [integral_fintype_prod_eq_pow (fun g : Point d × ℝ => exp ‖g.1‖),Fintype.card_fin]
  have he : (∫ g : Point d × ℝ, exp ‖g.1‖ ∂M.proposal.prod unitDraw) =
      ∫ x, exp ‖x‖ ∂M.proposal := by
    have hi : Integrable (fun g : Point d × ℝ => exp ‖g.1‖) (M.proposal.prod unitDraw) :=
      (measurePreserving_fst (ν := unitDraw)).integrable_comp_of_integrable (time_motion_gaussian M)
    rw [integral_prod _ hi]
    simp
  rw [he]
  rfl

/-- The actual displacement after all attempts is bounded by the sum of
all raw proposal norms on every noise stream. -/
theorem time_motion_birth {n : ℕ} (X : Label n → Point d)
    (e : EventNoise M.toSamplerData n) (a : Label n) :
    ‖eventBirth M.toSamplerData X e a - X (a.succAbove e.2.1)‖ ≤ timeMotionRaw M e.2.2 := by
  let f := fun x i => attempt M.toSamplerData (M.likelihood (X a)) x (e.2.2 i)
  have hs (x : Point d) (i) : ‖f x i - x‖ ≤ ‖(e.2.2 i).1‖ := by
    unfold f attempt
    dsimp only
    split
    · rw [add_sub_cancel_left]
    · rw [sub_self,norm_zero]
      exact norm_nonneg _
  have hl (l : List (Fin M.toSamplerData.T)) (x) :
      ‖l.foldl f x - x‖ ≤ (l.map (fun i => ‖(e.2.2 i).1‖)).sum := by
    induction l generalizing x with
    | nil => simp
    | cons i l ih =>
      rw [List.foldl_cons,List.map_cons,List.sum_cons,add_comm]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (f x i) _).trans (add_le_add (ih _) (hs x i))
  have h := hl (List.finRange M.toSamplerData.T) (X (a.succAbove e.2.1))
  rw [List.finRange,List.map_ofFn,List.sum_ofFn] at h
  exact h

end ParticleReview.Shrinking
