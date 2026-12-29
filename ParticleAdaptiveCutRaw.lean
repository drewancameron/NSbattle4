module

public import ParticleAdaptiveCut
public import RecordCutRawMeasurable
public import StepObservationPaths

/-! # Raw adaptive records and strict moving cuts as measurable vector paths

The finite clock expansion following G5.24 includes the entire initial cloud
and the fractional last birth. Each shell crossing removes every tied contribution
at once. At an integral terminal event the extra birth has weight zero.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open NestedSampling
namespace ParticleReview.AdaptiveRule
variable {d a : ℕ} {M : Model d} (S : AdaptiveRule M) {H : ℝ}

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

/-- The continuous part of a moving cut keeps the labels strictly inside the terminal cut. -/
def recordCutFixedTerm (F : Fin a → RecordCutTest d) (hH : 0 ≤ H) (n : ℕ)
    (ω : Noise M.toSamplerData n) (j : Fin a) : C(ClockInterval H, ℝ) :=
  if (F j).moving then
    ⟨fun t => Real.sqrt (population n) *
        ((∑ k, horizonWeight n H k t * cutTest M (r H) (F j).mark (S.horizonPosition n H ω k)) -
          fluidLiveMean M t (F j).mark), by
      apply continuous_const.mul
      apply Continuous.sub
      · exact continuous_finsetSum _ (fun k _ => (horizonWeight n H k).continuous.mul continuous_const)
      · exact (continuous_fluidLiveMean_borel M (F j).measurable
          (F j).bounded.choose_spec).comp continuous_subtype_val⟩
  else S.fixedRecordPath n hH (F j).measurable (F j).bounded ω

def recordCutJumpTerm (F : Fin a → RecordCutTest d) (n : ℕ) (k : HorizonRecord n H)
    (ω : Noise M.toSamplerData n) (j : Fin a) : C(ClockInterval H, ℝ) :=
  if (F j).moving then
    ⟨fun t => Real.sqrt (population n) * (horizonWeight n H k t *
        (F j).mark (S.horizonPosition n H ω k)), continuous_const.mul
        ((horizonWeight n H k).continuous.mul continuous_const)⟩
  else 0

theorem measurable_recordCutFixedTerm (F : Fin a → RecordCutTest d) (hH : 0 ≤ H)
    (n : ℕ) (j : Fin a) : Measurable (fun ω => S.recordCutFixedTerm F hH n ω j) := by
  by_cases hj : (F j).moving = true
  · simp only [recordCutFixedTerm, hj, ite_true]
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact measurable_const.mul ((Finset.measurable_sum _ fun k _ => measurable_const.mul
      ((movingCut_test_bound M (F j).measurable (F j).bounded.choose_spec (r H)).1.comp
        (S.measurable_horizonPosition n k))).sub measurable_const)
  · simp only [recordCutFixedTerm, ite_eq_right hj]
    exact S.measurable_fixedRecordPath n hH (F j).measurable (F j).bounded

theorem measurable_recordCutJumpTerm (F : Fin a → RecordCutTest d) (n : ℕ)
    (k : HorizonRecord n H) (j : Fin a) :
    Measurable (fun ω => S.recordCutJumpTerm F n k ω j) := by
  by_cases hj : (F j).moving = true
  · simp only [recordCutJumpTerm, hj, ite_true]
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact measurable_const.mul (measurable_const.mul ((F j).measurable.comp
      (S.measurable_horizonPosition n k)))
  · simp only [recordCutJumpTerm, ite_eq_right hj]
    exact measurable_const

theorem recordCutValue_eq_clockSum (F : Fin a → RecordCutTest d) (hH : 0 ≤ H) (n : ℕ)
    (ω : Noise M.toSamplerData n) (j : Fin a) (t : ClockInterval H) :
    S.recordCutValue F n ω t j = S.recordCutFixedTerm F hH n ω j t +
      ∑ k : HorizonRecord n H, if t < recordShellClock M hH (S.horizonPosition n H ω k)
        then S.recordCutJumpTerm F n k ω j t else 0 := by
  classical
  by_cases hj : (F j).moving = true
  · simp only [recordCutValue, RecordCutTest.test, recordCutFixedTerm, recordCutJumpTerm,
      hj, ite_true, ContinuousMap.coe_mk, centeredRecord, fluidRecordMean_cutTest]
    rw [S.recordAt_eq_horizonSum n ω t]
    simp_rw [cutTest_eq_final_add_clock M hH t (F j).mark, mul_add]
    rw [Finset.sum_add_distrib]
    simp only [add_sub_right_comm, mul_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> simp
  · simp only [recordCutValue, RecordCutTest.test, recordCutFixedTerm, recordCutJumpTerm,
      ite_eq_right hj, ContinuousMap.zero_apply, ite_self, Finset.sum_const_zero, add_zero]
    rfl

theorem finiteJumpExpansion_recordCut (F : Fin a → RecordCutTest d) (hH : 0 ≤ H) (n : ℕ) :
    finiteJumpExpansion (fun (ω : Noise M.toSamplerData n) (t : ClockInterval H) =>
      S.recordCutValue F n ω t) := by
  refine ⟨HorizonRecord n H, inferInstance, _, _, _,
    measurable_optionalPathVector some _ (S.measurable_recordCutFixedTerm F hH n),
    fun k => measurable_optionalPathVector some _ (S.measurable_recordCutJumpTerm F n k),
    fun k => (measurable_recordShellClock M hH).comp (S.measurable_horizonPosition n k), ?_⟩
  intro ω t
  funext j
  simp only [Pi.add_apply, Finset.sum_apply, ite_apply, Pi.zero_apply]
  exact S.recordCutValue_eq_clockSum F hH n ω j t

/-- One càdlàg vector for the entire list, including repeated coordinates. -/
def recordCutRawPath (F : Fin a → RecordCutTest d) (hH : 0 ≤ H)
    (n : ℕ) : Noise M.toSamplerData n → DPath H (Fin a) :=
  (S.finiteJumpExpansion_recordCut F hH n).path

@[simp] theorem recordCutRawPath_apply (F : Fin a → RecordCutTest d) (hH : 0 ≤ H)
    (n : ℕ) (ω : Noise M.toSamplerData n) (t : ClockInterval H) :
    (S.recordCutRawPath F hH n ω).val t = S.recordCutValue F n ω t := rfl

theorem measurable_recordCutRawPath (F : Fin a → RecordCutTest d) (hH : 0 ≤ H)
    (n : ℕ) : Measurable (S.recordCutRawPath F hH n) :=
  (S.finiteJumpExpansion_recordCut F hH n).measurable_path hH

end ParticleReview.AdaptiveRule
