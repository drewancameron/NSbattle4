module

public import EvidenceResponseHorizon
public import EvidenceRecordedStop

/-! # The recorded-cloud variance with the exact response near the first strict hit -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace NestedSampling
variable {d m l : ℕ}

/-- Local uniform consistency over completed event indices. All horizons and
clouds are evaluated on one physical row. The exact response in this
intermediate result contains population integrals. -/
theorem recordedOracleEvidenceVariance_local (M : Model d) (F : Tests M m l) {t : ℝ}
    (ht : 0 < t) (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ∃ k : ℕ, |(k : ℝ)/population n-t| < η ∧
        ε ≤ |recordedOracleEvidenceVariance M ((k : ℝ)/population n) n ω -
          limitCov M F t .evidence t .evidence|}) atTop (𝓝 0) := by
  obtain ⟨C,hC,hbound⟩ := recordedOracleEvidenceVariance_horizon_bound M
    (U := t+1) (by linarith)
  have hc : 0 < C+1 := by linarith
  refine ⟨min 1 ((ε/2)/(C+1)), lt_min zero_lt_one (div_pos (half_pos hε) hc), ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (recordedOracleEvidenceVariance_consistent M F ht.le (ε/2) (half_pos hε)) (fun _ => bot_le)
  intro n
  apply measure_mono
  rintro ω ⟨k,hnear,hbad⟩
  let u := (k : ℝ)/population n
  change |u-t| < _ at hnear
  have hdiff := lt_of_lt_of_le hnear (min_le_left _ _)
  have hu : u ∈ Icc 0 (t+1) := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) (by unfold population; positivity), ?_⟩
    linarith [le_abs_self (u-t)]
  have huv := hbound n ω u t hu ⟨ht.le, by linarith⟩
  have hsmall := (lt_div_iff₀ hc).mp (lt_of_lt_of_le hnear (min_le_right _ _))
  have herr : |recordedOracleEvidenceVariance M u n ω -
      recordedOracleEvidenceVariance M t n ω| < ε/2 := by
    nlinarith [abs_nonneg (u-t)]
  change ε ≤ |recordedOracleEvidenceVariance M u n ω - _| at hbad
  change ε/2 ≤ |recordedOracleEvidenceVariance M t n ω - _|
  linarith [abs_sub_le (recordedOracleEvidenceVariance M u n ω)
    (recordedOracleEvidenceVariance M t n ω) (limitCov M F t .evidence t .evidence)]

/-- The original sampler's first strict stop preserves consistency of the sum
of the two recorded variance contributions evaluated with the exact response. -/
theorem recordedOracleEvidenceVariance_at_stop_consistent (M : Model d) (F : Tests M m l)
    {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) (heq : remainderCentre M t = δ * deadCentre M t)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |recordedOracleEvidenceVariance M
        ((stopIndex M.toSamplerData n ω δ : ℝ)/population n) n ω -
          limitCov M F t .evidence t .evidence|}) atTop (𝓝 0) := by
  obtain ⟨η,hη,hfit⟩ := recordedOracleEvidenceVariance_local M F ht ε hε
  obtain ⟨_,_,_,_,_,_,_,hstop⟩ := generalJointCLT M F (t+1) (by linarith)
  obtain ⟨u,_,_,hu,_,_,hc⟩ := hstop δ hδ
  obtain rfl := hu t ht heq
  obtain ⟨hindex,_⟩ := hc (by linarith)
  have h := (hindex η hη).add hfit
  rw [zero_add] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
  intro n
  apply (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  by_cases hnear : |(stopIndex M.toSamplerData n ω δ : ℝ)/population n-t| < η
  · exact Or.inr ⟨_,hnear,hω⟩
  · exact Or.inl (le_of_not_gt hnear)

end NestedSampling
