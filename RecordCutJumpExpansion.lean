module

public import RecordCutJumpData
public import MovingCutTimeModulus

/-! # Continuous coefficients of the actual finite record path in the proof of G5.24 -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NestedSampling
variable {d m l : ℕ} {H : ℝ}

def recordCutFixedTerm (M : Model d) (F : Tests M m l) (hH : 0 ≤ H) (n : ℕ)
    (ω : Noise M.toSamplerData n) : Fin m ⊕ Fin l → C(ClockInterval H, ℝ)
  | .inl j => fixedRecordPath M n hH (F.record_measurable_bounded j).1 (F.record_measurable_bounded j).2 ω
  | .inr j => ⟨fun t => Real.sqrt (population n) *
        ((∑ k, horizonWeight n H k t * cutTest M (r H) (F.base j) (horizonPosition M n H ω k)) -
          fluidLiveMean M t (F.base j)), by
      apply continuous_const.mul
      apply Continuous.sub
      · exact continuous_finsetSum _ (fun k _ => (horizonWeight n H k).continuous.mul continuous_const)
      · exact (continuous_fluidLiveMean_borel M (F.continuous_base j).measurable
          (F.bounded_base j).choose_spec).comp continuous_subtype_val⟩

def recordCutJumpTerm (M : Model d) (F : Tests M m l) (n : ℕ) (k : HorizonRecord n H)
    (ω : Noise M.toSamplerData n) : Fin m ⊕ Fin l → C(ClockInterval H, ℝ)
  | .inl _ => 0
  | .inr j => ⟨fun t => Real.sqrt (population n) * (horizonWeight n H k t *
        F.base j (horizonPosition M n H ω k)), continuous_const.mul
        ((horizonWeight n H k).continuous.mul continuous_const)⟩

theorem measurable_recordCutFixedTerm (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (n : ℕ) (j : Fin m ⊕ Fin l) : Measurable (fun ω => recordCutFixedTerm M F hH n ω j) := by
  cases j with
  | inl j => exact measurable_fixedRecordPath M n hH (F.record_measurable_bounded j).1 (F.record_measurable_bounded j).2
  | inr j =>
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact measurable_const.mul ((Finset.measurable_sum _ fun k _ => measurable_const.mul
      ((movingCut_test_bound M (F.continuous_base j).measurable (F.bounded_base j).choose_spec (r H)).1.comp
        (measurable_horizonPosition M n k))).sub measurable_const)

theorem measurable_recordCutJumpTerm (M : Model d) (F : Tests M m l) (n : ℕ)
    (k : HorizonRecord n H) (j : Fin m ⊕ Fin l) :
    Measurable (fun ω => recordCutJumpTerm M F n k ω j) := by
  cases j with
  | inl j => exact measurable_const
  | inr j =>
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact measurable_const.mul (measurable_const.mul ((F.continuous_base j).measurable.comp
      (measurable_horizonPosition M n k)))

theorem fluctuation_eq_clockSum (M : Model d) (F : Tests M m l) (hH : 0 ≤ H) (n : ℕ)
    (ω : Noise M.toSamplerData n) (j : Fin m ⊕ Fin l) (t : ClockInterval H) :
    fluctuation M F n ω t (recordCutCoord j) = recordCutFixedTerm M F hH n ω j t +
      ∑ k : HorizonRecord n H, if t < recordShellClock M hH (horizonPosition M n H ω k)
        then recordCutJumpTerm M F n k ω j t else 0 := by
  classical
  cases j with
  | inl j =>
    simp only [recordCutJumpTerm, ContinuousMap.zero_apply, ite_self, Finset.sum_const_zero, add_zero]
    rfl
  | inr j =>
    change Real.sqrt (population n) * (recordAt M n ω t (cutTest M (r t) (F.base j)) - _) =
      Real.sqrt (population n) * (_ - _) + _
    rw [recordAt_eq_horizonSum M n ω t]
    simp_rw [cutTest_eq_final_add_clock M hH t (F.base j), mul_add]
    rw [Finset.sum_add_distrib]
    simp only [add_sub_right_comm, mul_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> simp [recordCutJumpTerm]

end NestedSampling
