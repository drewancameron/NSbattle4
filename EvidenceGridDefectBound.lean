module

public import EvidenceGridDefectIntegral
public import EvidenceRecordedKernelIntegral

/-! # Cumulative empirical grid error on the recorded sites -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NestedSampling
variable {d : ℕ}

/-- On the one calibration event, a common error bound for all accrued sites
and all starting cells. Both replacement errors are evaluated on the same row. -/
theorem gridCorrectionDefect_bound (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    (n : ℕ) (ω : Noise M.toSamplerData n) {η : ℝ} (hη : 0 ≤ η)
    (hfit : ∀ a ∈ Icc (0:ℝ) 1, |fittedMass M ω.1 a-a| ≤ η)
    {j : ℕ} (hj : j ≤ completed n H) {x : Point d}
    (hx : x ∈ recordedSites M.toSamplerData n ω (completed n H)) :
    |gridCorrectionDefect M ω.1 (completed n H) (fun i => evidenceCorrection M ((i:ℝ)/population n) H) j x| ≤
      ((3+H)*(1+H)+2*(2+H)*Real.exp H)*(η+1/population n) +
        (∫ s in Ioo 0 H, recordedKernelError M H n ω s (fun _ => M.likelihood)) +
        (∫ s in Ioo 0 H, recordedKernelError M H n ω s (fun u => evidenceCorrection M (max 0 (min u H)) H)) := by
  let F := fun u => evidenceCorrection M (max 0 (min u H)) H
  have he (s : ℝ) (hs : s ∈ Ioo 0 H) : F s = evidenceCorrection M s H := by
    simp [F,min_eq_left hs.2.le,max_eq_right hs.1.le]
  have hL := integrableOn_recordedKernelError M H n ω (F := fun _ => M.likelihood)
    (M.toSamplerData.likelihood_measurable.comp measurable_snd)
    (fun _ _ y => (abs_of_pos (M.likelihood_pos y)).trans_le (M.likelihood_le_one y))
  have hF := integrableOn_recordedKernelError M H n ω (F := F) (measurable_clampedEvidenceCorrection M hH)
    (fun s hs y => by rw [he s hs]; exact abs_evidenceCorrection_le M hs.1.le hs.2.le y)
  refine gridCorrectionDefect_bound_of_envelopes M hH n ω.1 hη hfit hj x hL hF
    (fun _ => recordedKernelError_nonneg ..) (fun _ => recordedKernelError_nonneg ..) ?_ ?_
  · intro s _ hcut
    simpa only [ite_eq_left hcut] using le_recordedKernelError M H n ω s (fun _ => M.likelihood) hx
  · intro s hs hcut
    simpa only [ite_eq_left hcut, he s hs] using le_recordedKernelError M H n ω s F hx

end NestedSampling
