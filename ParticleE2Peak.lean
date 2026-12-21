module

public import ParticleE2Base
import KernelContinuity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # E2. Continuity of the holding probability and integrability of its loss -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NestedSampling
open scoped Topology
namespace ParticleReview
variable {d : ℕ} (M : Model d)

/-- The strict acceptance boundary has zero proposal mass at every fixed
time and seed. This includes the likelihood maximiser and time zero. -/
theorem continuous_rareAcceptance : Continuous (Function.uncurry (rareAcceptance M)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  change ContinuousAt (fun w : ℝ × Point d =>
    ∫ e, massAcceptance M (r w.1) w.2 (w.2 + e) ∂M.proposal) z
  apply continuousAt_of_dominated (bound := fun _ => (1 : ℝ))
  · refine Eventually.of_forall fun w => ?_
    have hy : Measurable (fun e : Point d => w.2 + e) := measurable_const.add measurable_id
    have hp := M.p_smooth.continuous.measurable
    exact (Measurable.ite (measurableSet_lt (M.measurable_mass.comp hy) measurable_const)
      (measurable_const.min ((hp.comp hy).div measurable_const)) measurable_const).aestronglyMeasurable
  · refine Eventually.of_forall fun w => ae_of_all _ fun e => ?_
    obtain ⟨hl,hu⟩ := massAcceptance_mem_Icc M (r w.1) w.2 (w.2 + e)
    rwa [Real.norm_eq_abs,abs_of_nonneg hl]
  · exact integrable_const _
  · filter_upwards [ae_proposal_mass_ne M z.2 (r z.1)] with e he
    have hy : Continuous (fun w : ℝ × Point d => w.2 + e) := continuous_snd.add continuous_const
    have hm := M.continuous_mass.comp hy
    have hr : Continuous (fun w : ℝ × Point d => r w.1) := Real.continuous_exp.comp continuous_fst.neg
    rcases lt_or_gt_of_ne he with hl | hg
    · have h : Continuous (fun w : ℝ × Point d => min 1 (M.p (w.2 + e) / M.p w.2)) :=
        continuous_const.min ((M.p_smooth.continuous.comp hy).div
          (M.p_smooth.continuous.comp continuous_snd) (fun w => (M.p_pos w.2).ne'))
      apply h.continuousAt.congr_of_eventuallyEq
      filter_upwards [hm.continuousAt.eventually_lt hr.continuousAt hl] with w hw
      exact ite_eq_left (show M.mass (w.2 + e) < r w.1 from hw)
    · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hr.continuousAt.eventually_lt hm.continuousAt hg] with w hw
      exact ite_eq_right (show ¬ M.mass (w.2 + e) < r w.1 from hw.not_gt)

/-- All T rejections use the same seed. -/
theorem continuous_rareHolding : Continuous (Function.uncurry (rareHolding M)) :=
  ((continuous_const (y := (1 : ℝ))).sub (continuous_rareAcceptance M)).pow M.T

/-- The uniform proposal estimate controls the entire tail of the exponent. -/
theorem integrableOn_rareLoss
    (htail : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 ≤ s → ∀ x, 1 - rareHolding M s x ≤ C * r s)
    (x : Point d) {s : ℝ} (hs : 0 ≤ s) :
    IntegrableOn (fun v => 1 - rareHolding M v x) (Ioi s) := by
  obtain ⟨C,_,hC⟩ := htail
  have hm : Measurable (fun v => rareHolding M v x) :=
    (measurable_rareHolding M).of_uncurry_right
  have hi : Integrable (fun v => C * r v) (volume.restrict (Ioi s)) :=
    Integrable.const_mul (integrableOn_exp_neg_Ioi s) C
  have hb : ∀ᵐ v ∂volume.restrict (Ioi s), ‖1 - rareHolding M v x‖ ≤ C * r v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (rareHolding_mem_Icc M v x).2)]
    exact hC v (hs.trans (le_of_lt hv)) x
  exact Integrable.mono' hi (measurable_const.sub hm).aestronglyMeasurable hb

end ParticleReview
