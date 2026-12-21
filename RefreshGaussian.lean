module

public import RefreshOperator
public import MetropolisBirth
import KernelInvariance

/-! # The Gaussian sampler as an ordered refreshment product

At likelihood level zero every proposed location passes the likelihood test.
Censoring that prior Metropolis move at the destination gives precisely one
physical attempt, including from a seed tied with the deleted label.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace NestedSampling
variable {d : ℕ}

/-- The cutoff is tested on the proposal, with no cutoff assumption on the seed. -/
theorem refreshStep_gaussian_eq_attemptTest (M : Model d) (a : ℝ) (f : Point d → ℝ)
    (hf : Measurable f) {C : ℝ} (hb : ∀ y, |f y| ≤ C) (x : Point d) :
    refreshStep M (metropolisKernel M.toSamplerData 0) a f x = attemptTest M a f x := by
  let g := fun y => if M.mass y < a then f y else f x
  have hg : Measurable g :=
    Measurable.ite (measurableSet_lt M.measurable_mass measurable_const) hf measurable_const
  have bg (y) : |g y| ≤ C := by unfold g; split <;> exact hb _
  have gx : g x = f x := by simp [g]
  have hl (y : Point d) : 0 < M.likelihood y := Real.exp_pos _
  unfold refreshStep
  rw [integral_metropolisKernel M.toSamplerData 0 x g hg bg]
  simp only [gx,attemptTest,Model.proposal,acceptanceProbability,Model.toSamplerData,
    hl,M.p_pos,true_and]
  apply integral_congr_ae
  filter_upwards with e
  by_cases h : M.mass (x+e) < a
  · simp [g,h]
  · simp [g,h]
    ring

/-- The unrestricted Gaussian transition is the attempt at unit prior mass. -/
theorem integral_gaussianRefresh_eq_attemptTest (M : Model d) (f : Point d → ℝ)
    (hf : Measurable f) {C : ℝ} (hb : ∀ y, |f y| ≤ C) (x : Point d) :
    (∫ y, f y ∂metropolisKernel M.toSamplerData 0 x) = attemptTest M 1 f x := by
  simpa only [refreshStep,ite_eq_left (M.mass_lt_one _)] using
    refreshStep_gaussian_eq_attemptTest M 1 f hf hb x

/-- Every attempt, including a rejection, consumes one factor of the list. -/
theorem refreshProduct_gaussian_eq_iterate (M : Model d) (a : ℝ) (k : ℕ)
    (f : Point d → ℝ) (hf : Measurable f) {C : ℝ} (hb : ∀ y, |f y| ≤ C) :
    refreshProduct M (List.replicate k (metropolisKernel M.toSamplerData 0)) a f =
      (attemptTest M a)^[k] f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, Function.iterate_succ_apply']
    change refreshStep M _ a (refreshProduct M (List.replicate k _) a f) = _
    rw [ih]
    exact funext (refreshStep_gaussian_eq_attemptTest M a _
      (measurable_iterate_attemptTest M a k hf) (abs_iterate_attemptTest_le M a k hb))

theorem refreshProduct_gaussian_eq_replacementTest (M : Model d) (a : ℝ)
    (f : Point d → ℝ) (hf : Measurable f) {C : ℝ} (hb : ∀ y, |f y| ≤ C) :
    refreshProduct M (List.replicate M.T (metropolisKernel M.toSamplerData 0)) a f =
      replacementTest M a f :=
  refreshProduct_gaussian_eq_iterate M a M.T f hf hb

/-- At the actual deleted mass the ordered product recovers the conditional
physical walk from any surviving seed, with ties retained. -/
theorem walkTest_eq_refreshProduct_gaussian (M : Model d) (z : Point d)
    (f : Point d → ℝ) (hf : Measurable f) {C : ℝ} (hb : ∀ y, |f y| ≤ C) (x : Point d) :
    walkTest M.toSamplerData (M.likelihood z) f x =
      refreshProduct M (List.replicate M.T (metropolisKernel M.toSamplerData 0)) (M.mass z) f x := by
  rw [refreshProduct_gaussian_eq_replacementTest M _ f hf hb]
  exact walkTest_eq_replacementTest M M.likelihood_lt_iff_mass_lt z f hf hb x

end NestedSampling
