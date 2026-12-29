module

public import ParticleAdaptiveRevealedGap
public import ParticleAdaptiveCutBound

/-! # The two physical cutoffs, their clocks and the unit cut

The cutoff and its log use only completed events. The strict unit cut uses the
interpolated record on the very same row, including the fractional last birth. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter NestedSampling
open scoped Topology
namespace ParticleReview
variable {d : ℕ} {M : Model d}

/-- The moving test that determines both physical clock comparisons. -/
def RecordCutTest.unitCut (d : ℕ) : RecordCutTest d :=
  ⟨fun _ => 1, measurable_const, ⟨1,fun _ => abs_one.le⟩, true⟩

namespace AdaptiveRule
variable (S : AdaptiveRule M) (h : CutoffKind) (n : ℕ)

/-- At zero the current value is the initial maximum and the revealed value is one. -/
def cutoffAt (ω : Noise M.toSamplerData n) (t : ℝ) : ℝ :=
  match h with
  | .current => S.currentMass n ω (completed n t)
  | .revealed => S.revealedMass n ω (completed n t)

def scaledMass (ω : Noise M.toSamplerData n) (t : ℝ) : ℝ :=
  sqrt (population n) * (S.cutoffAt h n ω t - r t)

def scaledLogClock (ω : Noise M.toSamplerData n) (t : ℝ) : ℝ :=
  sqrt (population n) * (-log (S.cutoffAt h n ω t) - t)

def unitCutValue (ω : Noise M.toSamplerData n) (t : ℝ) : ℝ :=
  S.centeredRecord n ω t (cutTest M (r t) (fun _ => 1))

theorem unitCutValue_eq (ω : Noise M.toSamplerData n) {t : ℝ} (ht : 0 ≤ t) :
    S.unitCutValue n ω t =
      sqrt (population n) * (S.recordAt n ω t (cutTest M (r t) (fun _ => 1)) - 1) := by
  rw [unitCutValue, centeredRecord, fluidRecordMean_cutTest, fluidLiveMean_one M ht]

/-- G5.44. Both mass fluctuations are compared with minus r times the unit cut. -/
def massResidual (ω : Noise M.toSamplerData n) (t : ℝ) : ℝ :=
  S.scaledMass h n ω t + r t * S.unitCutValue n ω t

/-- G5.51. The scaled log clock has the same sign as the unit cut. -/
def clockResidual (ω : Noise M.toSamplerData n) (t : ℝ) : ℝ :=
  S.scaledLogClock h n ω t - S.unitCutValue n ω t

def logTaylorError (ω : Noise M.toSamplerData n) (t : ℝ) : ℝ :=
  S.scaledLogClock h n ω t + S.scaledMass h n ω t / r t

theorem clockResidual_eq (ω : Noise M.toSamplerData n) (t : ℝ) :
    S.clockResidual h n ω t = S.logTaylorError h n ω t - exp t * S.massResidual h n ω t := by
  have hr : r t ≠ 0 := (exp_pos _).ne'
  rw [clockResidual, logTaylorError, massResidual, show exp t = (r t)⁻¹ by simp [r,exp_neg]]
  field_simp
  ring

theorem measurable_cutoffAt (t : ℝ) : Measurable (fun ω => S.cutoffAt h n ω t) := by
  cases h with
  | current => exact S.measurable_currentMass n _
  | revealed => exact S.measurable_revealedMass n _

theorem measurable_unitCutValue (t : ℝ) : Measurable (fun ω => S.unitCutValue n ω t) :=
  S.measurable_recordCutValue (fun _ : Fin 1 => .unitCut d) n t 0

theorem measurable_scaledMass (t : ℝ) : Measurable (fun ω => S.scaledMass h n ω t) :=
  ((S.measurable_cutoffAt h n t).sub_const _).const_mul _

theorem measurable_scaledLogClock (t : ℝ) : Measurable (fun ω => S.scaledLogClock h n ω t) :=
  ((S.measurable_cutoffAt h n t).log.neg.sub_const _).const_mul _

theorem eventually_cutoffAt_eq_right (ω : Noise M.toSamplerData n) (t : ℝ) :
    ∀ᶠ s in 𝓝[≥] t, S.cutoffAt h n ω s = S.cutoffAt h n ω t := by
  filter_upwards [eventually_completed_eq_right n t] with s hs
  cases h <;> simp only [cutoffAt,hs]

end AdaptiveRule
end ParticleReview
