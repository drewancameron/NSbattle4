module

public import RefreshDraw
public import KernelInvariance
import all MetropolisBirth

/-! # Random-walk Metropolis refreshment for a fixed increment law

The prior acceptance rule and the strict destination cut are separate.
No symmetry or density assumption is needed to construct the transition
or to identify its action at any physical seed.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace NestedSampling
variable {d : ℕ} (M : Model d) (Q : Measure (Point d)) [IsProbabilityMeasure Q]

/-- Propose x+z with z distributed as Q and apply the prior Metropolis
acceptance rule. Level zero admits every positive likelihood. -/
def randomWalkKernel : Kernel (Point d) (Point d) where
  toFun x := (Q.prod unitDraw).map (attempt M.toSamplerData 0 x)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have h (x : Point d) : Measurable (attempt M.toSamplerData 0 x) :=
      measurable_attempt M.toSamplerData measurable_const measurable_const measurable_id
    simp_rw [Measure.map_apply (h _) hA]
    exact measurable_measure_prodMk_left
      ((measurable_attempt M.toSamplerData measurable_const measurable_fst measurable_snd) hA)

instance : IsMarkovKernel (randomWalkKernel M Q) where
  isProbabilityMeasure x := by
    change IsProbabilityMeasure ((Q.prod unitDraw).map (attempt M.toSamplerData 0 x))
    infer_instance

/-- Integrate out the independent acceptance uniform. -/
theorem integral_randomWalkKernel (f : Point d → ℝ) (hf : Measurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) (x : Point d) :
    (∫ y, f y ∂randomWalkKernel M Q x) = ∫ z, attemptPayoff M 1 f (x,z) ∂Q := by
  have h : Measurable (attempt M.toSamplerData 0 x) :=
    measurable_attempt M.toSamplerData measurable_const measurable_const measurable_id
  change (∫ y, f y ∂(Q.prod unitDraw).map (attempt M.toSamplerData 0 x)) = _
  rw [integral_map h.aemeasurable hf.aestronglyMeasurable,
    integral_prod (fun e => f (attempt M.toSamplerData 0 x e))
      (.of_bound (hf.comp h).aestronglyMeasurable B (ae_of_all _ fun e => hb _))]
  apply integral_congr_ae
  filter_upwards with z
  have hl : 0 < M.likelihood (x+z) := Real.exp_pos _
  simpa only [acceptanceProbability, Model.toSamplerData, hl, M.p_pos, true_and,
    ite_true, attemptPayoff, massAcceptance, M.mass_lt_one] using
      integrate_acceptance_uniform M.toSamplerData 0 x z f

/-- G2T.3 with increment law Q. A proposed tie is rejected and a surviving
seed on the boundary can still move to a strictly admitted destination. -/
theorem refreshStep_randomWalkKernel (a : ℝ) (f : Point d → ℝ) (hf : Measurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) (x : Point d) :
    refreshStep M (randomWalkKernel M Q) a f x = ∫ z, attemptPayoff M a f (x,z) ∂Q := by
  let g := fun y => if M.mass y < a then f y else f x
  have hg : Measurable g :=
    Measurable.ite (measurableSet_lt M.measurable_mass measurable_const) hf measurable_const
  have bg (y) : |g y| ≤ B := by unfold g; split <;> exact hb _
  have gx : g x = f x := by simp [g]
  unfold refreshStep
  rw [integral_randomWalkKernel M Q g hg bg x]
  apply integral_congr_ae
  filter_upwards with z
  simp only [attemptPayoff, massAcceptance, M.mass_lt_one, ite_true, gx]
  by_cases h : M.mass (x+z) < a
  · simp [g,h]
  · simp [g,h]
    ring

namespace RefreshSchedule

/-- The original attempt space realizes every factor by an independent
draw from this fixed prior transition. -/
def randomWalk : RefreshSchedule M :=
  ofKernels M (fun _ => randomWalkKernel M Q) (fun _ => inferInstance)

theorem randomWalk_moves : (randomWalk M Q).moves = List.replicate M.T (randomWalkKernel M Q) :=
  List.ofFn_const M.T _

end RefreshSchedule

/-- The Gaussian increment law recovers the original prior transition. -/
theorem randomWalkKernel_gaussian :
    randomWalkKernel M M.proposal = metropolisKernel M.toSamplerData 0 := by
  ext x : 1
  rfl

end NestedSampling
