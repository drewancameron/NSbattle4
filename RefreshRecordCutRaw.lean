module

public import RefreshRecordTightness
public import RefreshObservations
public import RecordCutRawMeasurable
public import StepObservationPaths

/-! # Raw scheduled records and strict moving cuts as measurable vector paths

The finite clock expansion following G5.24 includes the entire initial cloud
and the fractional last birth. Each shell crossing removes every tied contribution
at once. At an integral terminal event the extra birth has weight zero.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NestedSampling.RefreshSchedule
variable {d m l : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ} {ι : Type*} [Fintype ι]

def horizonPosition (n : ℕ) (H : ℝ) (ω : Noise M.toSamplerData n) :
    HorizonRecord n H → Point d
  | .inl i => S.live n ω 0 i
  | .inr j => S.birth n ω (j.val + 1)

theorem measurable_horizonPosition (n : ℕ) (k : HorizonRecord n H) :
    Measurable (fun ω => S.horizonPosition n H ω k) := by
  cases k with
  | inl i => exact (measurable_pi_apply i).comp measurable_fst
  | inr j => exact S.measurable_birth n (j.val+1)

theorem recordAt_eq_horizonSum (n : ℕ) (ω : Noise M.toSamplerData n)
    (t : ClockInterval H) (f : Point d → ℝ) :
    S.recordAt n ω t f =
      ∑ k : HorizonRecord n H, horizonWeight n H k t * f (S.horizonPosition n H ω k) := by
  classical
  have hk : completed n t < completed n H + 1 :=
    Nat.lt_succ_of_le (Nat.floor_mono (mul_le_mul_of_nonneg_left t.2.2 (by unfold population; positivity)))
  rw [Fintype.sum_sum_type]
  change S.recordAt n ω t f = (∑ i, (1 / population n) * f (S.live n ω 0 i)) +
    ∑ j : Fin (completed n H + 1), (cellPart n t j / population n) * f (S.birth n ω (j.val + 1))
  simp_rw [div_mul_eq_mul_div, one_mul]
  rw [← Finset.sum_div, ← Finset.sum_div, Fin.sum_univ_eq_sum_range
    (fun j => cellPart n t j * f (S.birth n ω (j+1))), sum_cellPart n t.2.1 hk]
  simp only [recordAt, recordMean, liveMean]
  split_ifs with he
  · rw [he, zero_mul, add_zero]
    rfl
  · unfold population
    ring

/-- The continuous part keeps exactly the records strictly inside the terminal cut. -/
def recordCutFixedTerm (F : RefreshTests M S.moves m l) (hH : 0 ≤ H) (n : ℕ)
    (ω : Noise M.toSamplerData n) : Fin m ⊕ Fin l → C(ClockInterval H, ℝ)
  | .inl j => S.fixedRecordPath n hH (F.record_measurable_bound S.markov_moves j).1
      (F.record_measurable_bound S.markov_moves j).2 ω
  | .inr j => ⟨fun t => Real.sqrt (population n) *
        ((∑ k, horizonWeight n H k t * cutTest M (r H) (F.base j) (S.horizonPosition n H ω k)) -
          fluidLiveMean M t (F.base j)), by
      apply continuous_const.mul
      apply Continuous.sub
      · exact continuous_finsetSum _ (fun k _ => (horizonWeight n H k).continuous.mul continuous_const)
      · exact (continuous_fluidLiveMean_borel M (F.continuous_base j).measurable
          (F.bounded_base j).choose_spec).comp continuous_subtype_val⟩

def recordCutJumpTerm (F : RefreshTests M S.moves m l) (n : ℕ) (k : HorizonRecord n H)
    (ω : Noise M.toSamplerData n) : Fin m ⊕ Fin l → C(ClockInterval H, ℝ)
  | .inl _ => 0
  | .inr j => ⟨fun t => Real.sqrt (population n) * (horizonWeight n H k t *
        F.base j (S.horizonPosition n H ω k)), continuous_const.mul
        ((horizonWeight n H k).continuous.mul continuous_const)⟩

theorem measurable_recordCutFixedTerm (F : RefreshTests M S.moves m l) (hH : 0 ≤ H)
    (n : ℕ) (j : Fin m ⊕ Fin l) : Measurable (fun ω => S.recordCutFixedTerm F hH n ω j) := by
  cases j with
  | inl j =>
    obtain ⟨hf,bf⟩ := F.record_measurable_bound S.markov_moves j
    exact S.measurable_fixedRecordPath n hH hf bf
  | inr j =>
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact measurable_const.mul ((Finset.measurable_sum _ fun k _ => measurable_const.mul
      ((movingCut_test_bound M (F.continuous_base j).measurable (F.bounded_base j).choose_spec (r H)).1.comp
        (S.measurable_horizonPosition n k))).sub measurable_const)

theorem measurable_recordCutJumpTerm (F : RefreshTests M S.moves m l) (n : ℕ)
    (k : HorizonRecord n H) (j : Fin m ⊕ Fin l) :
    Measurable (fun ω => S.recordCutJumpTerm F n k ω j) := by
  cases j with
  | inl j => exact measurable_const
  | inr j =>
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact measurable_const.mul (measurable_const.mul ((F.continuous_base j).measurable.comp
      (S.measurable_horizonPosition n k)))

theorem fluctuation_eq_clockSum (F : RefreshTests M S.moves m l) (hH : 0 ≤ H) (n : ℕ)
    (ω : Noise M.toSamplerData n) (j : Fin m ⊕ Fin l) (t : ClockInterval H) :
    S.fluctuation F n ω t (recordCutCoord j) = S.recordCutFixedTerm F hH n ω j t +
      ∑ k : HorizonRecord n H, if t < recordShellClock M hH (S.horizonPosition n H ω k)
        then S.recordCutJumpTerm F n k ω j t else 0 := by
  classical
  cases j with
  | inl j =>
    simp only [recordCutJumpTerm, ContinuousMap.zero_apply, ite_self, Finset.sum_const_zero, add_zero]
    rfl
  | inr j =>
    change Real.sqrt (population n) * (S.recordAt n ω t (cutTest M (r t) (F.base j)) - _) =
      Real.sqrt (population n) * (_ - _) + _
    rw [S.recordAt_eq_horizonSum n ω t]
    simp_rw [cutTest_eq_final_add_clock M hH t (F.base j), mul_add]
    rw [Finset.sum_add_distrib]
    simp only [add_sub_right_comm, mul_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> simp [recordCutJumpTerm]

omit [Fintype ι] in
theorem optional_recordCut_clockSum (F : RefreshTests M S.moves m l) (hH : 0 ≤ H)
    (i : ι → Option (Fin m ⊕ Fin l)) (n : ℕ) (ω : Noise M.toSamplerData n)
    (t : ClockInterval H) :
    (fun j => (i j).elim 0 (fun k => S.fluctuation F n ω t (recordCutCoord k))) =
      optionalPathVector i (S.recordCutFixedTerm F hH n ω) t +
      ∑ k : HorizonRecord n H, if t < recordShellClock M hH (S.horizonPosition n H ω k)
        then optionalPathVector i (S.recordCutJumpTerm F n k ω) t else 0 := by
  classical
  funext j
  simp only [Pi.add_apply, Finset.sum_apply, ite_apply, Pi.zero_apply]
  cases hi : i j with
  | none => simp [optionalPathVector,hi]
  | some k => simpa [optionalPathVector,hi] using S.fluctuation_eq_clockSum F hH n ω k t

/-- Omitted slots stay zero so the same expansion can be added to the
completed-event coordinates on their common clock interval. -/
theorem finiteJumpExpansion_recordCut (F : RefreshTests M S.moves m l) (hH : 0 ≤ H)
    (i : ι → Option (Fin m ⊕ Fin l)) (n : ℕ) :
    finiteJumpExpansion (fun (ω : Noise M.toSamplerData n) (t : ClockInterval H) j =>
      (i j).elim 0 (fun k => S.fluctuation F n ω t (recordCutCoord k))) :=
  ⟨HorizonRecord n H, inferInstance, _, _, _,
    measurable_optionalPathVector i _ (S.measurable_recordCutFixedTerm F hH n),
    fun k => measurable_optionalPathVector i _ (S.measurable_recordCutJumpTerm F n k),
    fun k => (measurable_recordShellClock M hH).comp (S.measurable_horizonPosition n k),
    S.optional_recordCut_clockSum F hH i n⟩

/-- One càdlàg vector for the entire list, including repeated coordinates. -/
def recordCutRawPath (F : RefreshTests M S.moves m l) (hH : 0 ≤ H)
    (i : ι → Fin m ⊕ Fin l) (n : ℕ) : Noise M.toSamplerData n → DPath H ι :=
  (S.finiteJumpExpansion_recordCut F hH (some ∘ i) n).path

@[simp] theorem recordCutRawPath_apply (F : RefreshTests M S.moves m l) (hH : 0 ≤ H)
    (i : ι → Fin m ⊕ Fin l) (n : ℕ) (ω : Noise M.toSamplerData n) (t : ClockInterval H) :
    (S.recordCutRawPath F hH i n ω).val t =
      fun j => S.fluctuation F n ω t (recordCutCoord (i j)) := rfl

theorem measurable_recordCutRawPath (F : RefreshTests M S.moves m l) (hH : 0 ≤ H)
    (i : ι → Fin m ⊕ Fin l) (n : ℕ) : Measurable (S.recordCutRawPath F hH i n) :=
  (S.finiteJumpExpansion_recordCut F hH (some ∘ i) n).measurable_path hH

end NestedSampling.RefreshSchedule
