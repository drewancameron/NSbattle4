module

import EvidenceGridDefectBound
import EvidenceRecordedKernelIntegral
public import EvidenceResponseTimeMesh
public import EvidenceGridResidual
public import RecordTies
import EvidenceRecordedCalibration

/-! # Consistency of the fitted grid correction at all recorded positions

A common calibration event and two integrated replacement errors control
the cumulative defect. The same sample may occur as both the calibration
cloud and the set of seeds. All probabilities here are outer probabilities.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace NestedSampling
variable {d : ℕ}

private theorem correction_transfer (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    (A B : ∀ n, Noise M.toSamplerData n → ℝ)
    (hA : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ A n ω}) atTop (𝓝 0))
    (hB : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ B n ω}) atTop (𝓝 0))
    {C : ℝ} (hC : 0 ≤ C)
    (hdef : ∀ n (ω : Noise M.toSamplerData n) (η : ℝ), 0 ≤ η →
      (∀ a ∈ Icc (0:ℝ) 1, |fittedMass M ω.1 a-a| ≤ η) →
      ∀ j ≤ completed n H, ∀ x ∈ recordedSites M.toSamplerData n ω (completed n H),
      |gridCorrectionDefect M ω.1 (completed n H)
        (fun i => evidenceCorrection M ((i:ℝ)/population n) H) j x| ≤
        C*(η+1/population n) + A n ω + B n ω)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ∃ j ≤ completed n H, ∃ x ∈ recordedSites M.toSamplerData n ω (completed n H),
        ε ≤ |empiricalGridCorrection M ω.1 (completed n H-j) j x -
          evidenceCorrection M ((j:ℝ)/population n) H x|}) atTop (𝓝 0) := by
  let η := ε / ((2*C+3)*Real.exp H)
  have hη : 0 < η := by unfold η; positivity
  have hprob := (recordedFittedMass_consistent M hη).add ((hA η hη).add (hB η hη))
  rw [zero_add,zero_add] at hprob
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprob
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [(Tendsto.const_div_atTop hN (1 : ℝ)).eventually (gt_mem_nhds hη)] with n hn
  have hp : 0 < population n := by unfold population; positivity
  have ht : (completed n H : ℝ)/population n ≤ H := (div_le_iff₀ hp).mpr (by
    rw [mul_comm]; exact Nat.floor_le (mul_nonneg hp.le hH))
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl (measure_union_le _ _)))
  rintro ω ⟨j,hj,x,hx,he⟩
  by_cases hfit : ∃ a ∈ Icc (0:ℝ) 1, η ≤ |fittedMass M ω.1 a-a|
  · exact Or.inl hfit
  right
  by_cases ha : η ≤ A n ω
  · exact Or.inl ha
  right
  by_contra hb
  have hf : ∀ a ∈ Icc (0:ℝ) 1, |fittedMass M ω.1 a-a| ≤ η :=
    fun a h => (lt_of_not_ge (fun e => hfit ⟨a,h,e⟩)).le
  have hX (i) : ω.1 i ∈ recordedSites M.toSamplerData n ω (completed n H) :=
    Or.inl ⟨i,rfl⟩
  have h := empiricalGridCorrection_sub_le_of_defect M ω.1 hX (hdef n ω η hη.le hf) j hj x hx
  have hbound : C*(η+1/population n)+A n ω+B n ω < η*(2*C+3) := by
    change 1/population n < η at hn
    change ¬ η ≤ B n ω at hb
    nlinarith [mul_le_mul_of_nonneg_left hn.le hC]
  apply (he.trans h).not_gt
  calc
    _ < η*(2*C+3)*Real.exp ((completed n H:ℝ)/population n) :=
      mul_lt_mul_of_pos_right hbound (Real.exp_pos _)
    _ ≤ η*(2*C+3)*Real.exp H := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht) (by positivity)
    _ = ε := by rw [mul_assoc,show η = ε / ((2*C+3)*Real.exp H) from rfl,div_mul_cancel₀ _ (by positivity)]

/-- Uniform consistency on the finite grid and all recorded sites up to H,
under the original run law. -/
theorem empiricalGridCorrection_consistent (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ∃ j ≤ completed n H, ∃ x ∈ recordedSites M.toSamplerData n ω (completed n H),
        ε ≤ |empiricalGridCorrection M ω.1 (completed n H-j) j x -
          evidenceCorrection M ((j:ℝ)/population n) H x|}) atTop (𝓝 0) := by
  let F := fun u => evidenceCorrection M (max 0 (min u H)) H
  have hm : Measurable (Function.uncurry (fun _ : ℝ => M.likelihood)) :=
    (EvidenceBounds.likelihood M).meas.comp measurable_snd
  have hL := recordedKernelError_integral_consistent M hH hm (B := 1) (fun _ _ x =>
    (abs_of_pos (M.likelihood_pos x)).trans_le (M.likelihood_le_one x))
  have hF := recordedKernelError_integral_consistent M hH (F := F)
    (measurable_clampedEvidenceCorrection M hH) (B := H)
    (fun _ _ => abs_evidenceCorrection_le M (le_max_left ..) (max_le hH (min_le_right ..)))
  refine correction_transfer M hH _ _ hL hF
    (C := (3+H)*(1+H)+2*(2+H)*Real.exp H) (by positivity) ?_ ε hε
  exact fun n ω _ hη hfit _ hj _ hx => gridCorrectionDefect_bound M hH n ω hη hfit hj hx

end NestedSampling
