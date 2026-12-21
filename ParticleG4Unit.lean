module
public import ParticleG4Zero
import FluidTrim
import RefreshCovarianceRegularity
import MovingCutTimeModulus

/-! # G4. Total split count and the no-pair fallback -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {t : ℝ}

theorem splitIntegral_unit_zero (hrev : S.Reversible) (ht : 0 ≤ t) :
    splitIntegral S 0 t (fun _ => 1) (fun _ => 1) = cutVariance S t + t := by
  rw [splitIntegral_zero S hrev ht measurable_const measurable_const
    (fun _ => abs_one.le) (fun _ => abs_one.le)]
  simp only [markedGramTarget, cutVariance, min_self, mul_one, fluidLiveMean_one M ht]
  ring

theorem splitPairs_unit_zero_rowL2 (hrev : S.Reversible) (ht : 0 ≤ t) :
    RowL2 M (fun n ω => splitPairs S n ω 0 t (fun _ => 1) (fun _ => 1) -
      (cutVariance S t + t)) := by
  rw [← splitIntegral_unit_zero S hrev ht]
  exact splitPairs_zero_rowL2 S hrev ht measurable_const measurable_const
    (fun _ => abs_one.le) (fun _ => abs_one.le)

theorem splitPairs_no_pair (hrev : S.Reversible) (ht : 0 < t) :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | splitPairs S n ω 0 t (fun _ => 1) (fun _ => 1) = 0}) atTop (𝓝 0) := by
  obtain ⟨hm,hb⟩ := movingCut_test_bound M (f := fun _ => 1) measurable_const
    (fun _ => abs_one.le) (r t)
  have hc : 0 ≤ cutVariance S t :=
    refreshXiCov_self_nonneg M S.moves S.markov_moves ht.le hm ⟨_,hb⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((splitPairs_unit_zero_rowL2 S hrev ht.le).prob t ht) (fun _ => bot_le)
  intro n
  apply measure_mono
  intro ω h
  simp only [mem_ofPred_eq] at h ⊢
  rw [h,zero_sub,abs_neg,abs_of_pos (by positivity)]
  exact le_add_of_nonneg_left hc

end ParticleReview
