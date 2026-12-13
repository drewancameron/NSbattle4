module

public import EvidenceEmpiricalGridHorizon
import StoppedEvidenceLLN

/-! # From one deterministic prefix to the first strict hit

The pathwise horizon bound transfers variance consistency at the single
deterministic prefix ending at ⌊Nt⌋ to the uncapped first strict stop.
`EvidenceWithinRunConsistency` supplies that fixed-time input.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace NestedSampling
variable {d m l : ℕ}

/-- Fixed-time consistency for the finite
within-run estimator. It concerns just one event index on each row. -/
def WithinRunEvidenceVarianceConsistentAt (M : Model d) (F : Tests M m l) (t : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n
    {ω | ε ≤ |withinRunEvidenceVariance M n (completed n t)
      (recordedEvidencePrefix M.toSamplerData n (completed n t) ω) -
      limitCov M F t .evidence t .evidence|}) atTop (𝓝 0)

private theorem completed_near {t η : ℝ} (ht : 0 ≤ t) (hη : 0 < η) :
    ∀ᶠ n in atTop, |(completed n t : ℝ)/population n - t| < η := by
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
  filter_upwards [(Tendsto.const_div_atTop hN (1 : ℝ)).eventually (gt_mem_nhds hη)] with n hn
  have hp : 0 < population n := by unfold population; positivity
  have hf : (completed n t : ℝ)/population n ≤ t := (div_le_iff₀ hp).mpr (by
    rw [mul_comm]; exact Nat.floor_le (mul_nonneg hp.le ht))
  refine lt_of_le_of_lt ?_ (show 1/population n < η from hn)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hf), le_div_iff₀ hp, sub_mul,
    div_mul_cancel₀ _ hp.ne', mul_comm]
  exact (sub_le_iff_le_add').mpr (Nat.lt_floor_add_one (population n*t)).le

/-- A deterministic Lipschitz estimate over the completed-event grid turns
single-index consistency into the local criterion on the same physical row. -/
theorem withinRunEvidenceVariance_local_of_fixed (M : Model d) (F : Tests M m l)
    {t : ℝ} (ht : 0 ≤ t) (hfixed : WithinRunEvidenceVarianceConsistentAt M F t) :
    RecordedVarianceLocallyConsistent M.toSamplerData t
      (limitCov M F t .evidence t .evidence) (withinRunEvidenceVariance M) := by
  intro ε hε
  obtain ⟨C,hC,hbound⟩ := withinRunEvidenceVariance_horizon_bound M (U := t+1) (by linarith)
  have hc : 0 < C+1 := by linarith
  let η := min 1 ((ε/4)/(C+1))
  have hη : 0 < η := lt_min zero_lt_one (div_pos (by positivity) hc)
  have hnear (u : ℝ) (h : |u-t| < η) : u ≤ t+1 ∧ C * |u-t| < ε/4 := by
    have h₁ := h.trans_le (min_le_left _ _)
    have h₂ := (lt_div_iff₀ hc).mp (h.trans_le (min_le_right _ _))
    exact ⟨by linarith [le_abs_self (u-t)], by nlinarith [abs_nonneg (u-t)]⟩
  refine ⟨η,hη,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hfixed (ε/2) (half_pos hε)) (Eventually.of_forall fun _ => bot_le) ?_⟩
  filter_upwards [completed_near ht hη] with n hn
  apply measure_mono
  rintro ω ⟨k,hk,hbad⟩
  let V := fun j => withinRunEvidenceVariance M n j
    (recordedEvidencePrefix M.toSamplerData n j ω)
  let u := (k : ℝ)/population n
  let v := (completed n t : ℝ)/population n
  obtain ⟨hu,hu'⟩ := hnear u hk
  obtain ⟨hv,hv'⟩ := hnear v hn
  have hd : |V k - V (completed n t)| ≤ C * |u-v| := hbound n ω k _ hu hv
  have htri := mul_le_mul_of_nonneg_left (abs_sub_le u t v) hC
  rw [abs_sub_comm t v, mul_add] at htri
  have hsmall : |V k - V (completed n t)| < ε/2 := by linarith only [hu',hv',hd,htri]
  change ε ≤ |V k - _| at hbad
  change ε/2 ≤ |V (completed n t) - _|
  linarith only [hsmall,hbad,abs_sub_le (V k) (V (completed n t))
    (limitCov M F t .evidence t .evidence)]

/-- Variance consistency at the first strict hit, conditional only on the
fixed-index statistical premise at the deterministic crossing. -/
theorem withinRunStoppedVariance_consistent_of_fixed (M : Model d) (F : Tests M m l)
    {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) (heq : remainderCentre M t = δ * deadCentre M t)
    (hfixed : WithinRunEvidenceVarianceConsistentAt M F t) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |recordedStopVariance M.toSamplerData δ (withinRunEvidenceVariance M) n ω -
        limitCov M F t .evidence t .evidence|}) atTop (𝓝 0) := by
  exact recordedStopVariance_consistent_of_local _
    (withinRunEvidenceVariance_local_of_fixed M F ht.le hfixed) (fun _ => stopIndexLLN M hδ ht heq) ε hε

/-- The reported completed total divided after centering by the concrete
prefix standard error has the standard-normal limit under the same premise. -/
theorem withinRunReportedEvidence_pivot_of_fixed (M : Model d) (F : Tests M m l)
    {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) (heq : remainderCentre M t = δ * deadCentre M t)
    (hfixed : WithinRunEvidenceVarianceConsistentAt M F t) :
    TendstoInDistribution (fun n ω => (stoppedTotal M hδ n ω - M.evidence) /
      withinRunReportedStandardError M δ n ω) atTop id (runLaw M.toSamplerData) (gaussianReal 0 1) := by
  simpa only [withinRunReportedStandardError, div_div_eq_mul_div, mul_comm (Real.sqrt _)] using
    stoppedEvidence_recorded_pivot_of_local M F hδ ht heq (measurable_withinRunEvidenceVariance M)
      (withinRunEvidenceVariance_local_of_fixed M F ht.le hfixed)

end NestedSampling
