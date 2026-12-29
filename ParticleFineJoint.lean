module

public import ParticleFinePower
public import ParticleFineTransfer
public import ParticleFineEvidence
public import ParticleFineRectangles
public import ParticleFineHazard
public import ParticleFineLog

/-! # Joint law with the corrected evidence

A nonnegative statistic whose lower levels can be tested by strict
rank cuts converges to a power of the first-entry exponential variable.
Its limiting law is independent of the corrected evidence fluctuation. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology NestedSampling Real
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ : ℕ → ℝ} {x : Point d} {C p : ℝ}

theorem fine_hazard_condition (hx : M.V x = 0) : FineHazard M (fineRate M x) :=
  fun he => fine_hazard M hx he

/-- Joint law of the statistic and the evidence contribution before division by Z. -/
def fineJointLaw (x : Point d) (C p : ℝ) : Measure (ℝ × ℝ) :=
  (finePowerLaw (fineRate_pos M x) C p).prod (gaussianReal 0 (lateVariance M).toNNReal)

instance fineJointLaw_isProbabilityMeasure (x : Point d) (C p : ℝ) :
    IsProbabilityMeasure (fineJointLaw M x C p) := by
  unfold fineJointLaw
  infer_instance

theorem fine_joint_of_tests (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n)
    (hr : Tendsto (fun n => population n * δ n) atTop (𝓝 0))
    (hC : 0 < C) (hp : 0 < p) {X : ∀ n, Noise M.toSamplerData n → ℝ}
    (hm : ∀ n, Measurable (X n)) (hn : ∀ n ω, 0 ≤ X n ω)
    (ht : ∀ a : ℝ, 0 < a → FineTest M δ a (fun n => {ω | X n ω < C*a^p})) :
    TendstoInDistribution (fun n ω => (X n ω, sqrt (population n) *
      (normalizedRemainder M δ n ω - M.evidence))) atTop id (runLaw M.toSamplerData)
        (fineJointLaw M x C p) := by
  have hd := mesh_tolerance_zero hr
  let Y := fun n ω => sqrt (population n) * (normalizedRemainder M δ n ω - M.evidence)
  have hY : ∀ n, Measurable (Y n) :=
    fun n => ((measurable_normalizedRemainder M δ n).sub_const _).const_mul _
  refine fine_joint _ X Y hm hY (finePowerLaw (fineRate_pos M x) C p)
    (gaussianReal 0 (lateVariance M).toNNReal) ?_
  intro a b
  rw [finePowerLaw_Iio _ hC hp]
  split
  · rename_i ha
    have hz := rpow_pos_of_pos (div_pos ha hC) (1/p)
    have hh := ht _ hz
    rw [one_div,rpow_inv_rpow (div_pos ha hC).le hp.ne',mul_div_cancel₀ _ hC.ne'] at hh
    rw [← one_div] at hh
    exact fine_transfer M (fineRate_pos M x) (fine_hazard_condition M hx) hδ hr hz
      (fun he => fine_evidence_prefix M hδ hd b he) (fine_gaussian_cdf M hδ hd b) hh
  · rename_i ha
    rw [zero_mul]
    refine tendsto_const_nhds.congr fun n => ?_
    have he : {ω | X n ω < a ∧ Y n ω < b} = ∅ :=
      eq_empty_of_forall_notMem fun ω h => ha ((hn n ω).trans_lt h.1)
    rw [he,measureReal_empty]

end ParticleReview.Shrinking
