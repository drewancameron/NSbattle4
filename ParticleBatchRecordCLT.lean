module

public import ParticleBatchVolterra
public import ParticleBatchLocalDrift
public import ParticleBatchDriving
public import ParticleBatchPolygonTightness
public import RefreshRecordTransfer

/-! # Finite projections of two-death records and their sources

G4.60–66 with a fixed prior-reversible schedule. Records are compared
against the ordered backward field. Initial coordinates need no
comparison and interpolated innovations cost at most one extra pair. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set NestedSampling
open scoped Topology
namespace ParticleReview.Batch
variable {d p : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ}

theorem integratedRecordResidual_tendsto (hrev : S.Reversible) (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    Tendsto (fun n => lpNorm (supError H (fun ω v => integratedRecordResidual S n ω v f))
      2 (runLaw M n)) atTop (𝓝 0) :=
  (integratedRecordResidual_tendsto_of_local S hrev hH hf hb
    (localDriftConvergence_of_borel S hrev H hf hb)).1

theorem recordComparisonError_tendsto (hrev : S.Reversible)
    {t : ℝ} (ht : t ∈ Icc 0 H) {f : Point d → ℝ} (hf : Measurable f)
    {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    Tendsto (fun n => lpNorm (fun ω => recordComparisonError S n ω t f) 2
      (runLaw M n)) atTop (𝓝 0) :=
  recordComparisonError_tendsto_of_local S hrev
    (localDriftConvergence_of_borel S hrev H) ht hf hb

/-- Pick a record polygon, the initial empirical fluctuation held
constant, or the polygon of paired innovations, on the same row. -/
def recordSourcePath (n : ℕ) (k : RecordSourceKind) (f : Point d → ℝ) (ω : Noise M n) :
    C(ClockInterval H, ℝ) :=
  match k with
  | .record => fixedRecordPath S n f ω
  | .initial => ContinuousMap.const _ (centeredRecord S n ω 0 f)
  | .innovation => fixedInnovationPath S n f ω

theorem measurable_recordSourcePath (n : ℕ) (k : RecordSourceKind)
    {f : Point d → ℝ} (hf : Measurable f) :
    Measurable (recordSourcePath S (H := H) n k f) := by
  cases k with
  | record => exact measurable_fixedRecordPath S n hf
  | innovation => exact measurable_fixedInnovationPath S n hf
  | initial =>
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact measurable_const.mul ((measurable_recordMean S n 0 hf).sub_const _)

private theorem comparison (hrev : S.Reversible)
    (k : RecordSourceKind) (t : ClockInterval H) (f : Point d → ℝ)
    (hf : Measurable f) (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B)
    (hm : ∀ n, Measurable (generalDrivingNoise S t (S.recordSourceInitial k t f)
      (S.recordSourceCurve k t f) n)) :
    let E (n : ℕ) (ω : Noise M n) := recordSourcePath S n k f ω t -
      generalDrivingNoise S t (S.recordSourceInitial k t f) (S.recordSourceCurve k t f) n ω
    (∀ n, MemLp (E n) 2 (runLaw M n)) ∧
      Tendsto (fun n => lpNorm (E n) 2 (runLaw M n)) atTop (𝓝 0) := by
  have hmeas (n) := (ContinuousMap.measurable_iff_eval.mp
    (measurable_recordSourcePath S n k hf) t).sub (hm n)
  obtain ⟨B,hb⟩ := bf
  cases k with
  | record =>
    intro E
    refine ⟨fun n => ?_, recordComparisonError_tendsto S hrev t.2 hf hb⟩
    exact MemLp.of_bound (hmeas n).aestronglyMeasurable _ (ae_of_all _ fun ω =>
      (abs_sub ..).trans (add_le_add (abs_polygon_le S n ω t.2 hf hb)
        (abs_backwardNoise_le S n ω t.2 hb)))
  | initial =>
    simp [recordSourcePath,RefreshSchedule.recordSourceInitial,RefreshSchedule.recordSourceCurve,
      generalDrivingNoise,innovation,prediction_zero]
  | innovation =>
    intro E
    let b (n : ℕ) := 4*B/Real.sqrt (population (n+1))
    have hbound (n) (ω) : |E n ω| ≤ b n := by
      let j := completed n t
      have he : E n ω = cellFraction n t * innovation S n j f ω / Real.sqrt (population (n+1)) := by
        simp only [E,recordSourcePath,fixedInnovationPath,ContinuousMap.coe_mk,
          RefreshSchedule.recordSourceInitial,RefreshSchedule.recordSourceCurve,generalDrivingNoise,
          centeredRecord_zero,Finset.sum_const_zero,zero_div,integral_zero,sub_zero,mul_zero,zero_add]
        rw [sum_cellWeight n t.2.1 (Nat.lt_succ_of_le (completed_mono n t.2.2))
          (fun i => innovation S n i f ω), add_div, add_sub_cancel_left]
      rw [he, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), abs_mul,
        abs_of_nonneg (cellFraction_mem n t.2.1).1]
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      exact (mul_le_of_le_one_left (abs_nonneg _) (cellFraction_mem n t.2.1).2.le).trans
        (abs_innovation_le S n j hb ω)
    have hlim : Tendsto b atTop (𝓝 0) :=
      (Real.tendsto_sqrt_atTop.comp population_tendsto).const_div_atTop _
    refine ⟨fun n => MemLp.of_bound (hmeas n).aestronglyMeasurable _ (ae_of_all _ (hbound n)),
      squeeze_zero (fun _ => lpNorm_nonneg) (fun n => ?_) hlim⟩
    have hB := (abs_nonneg _).trans (hb 0)
    have hb0 : 0 ≤ b n := by unfold b; positivity
    exact (lpNorm_mono_real (memLp_const (b n)) (hbound n)).trans_eq
      (by simp [Real.norm_eq_abs,abs_of_nonneg hb0])

theorem recordSource_vector_clt (hrev : S.Reversible)
    (hH : 0 ≤ H) (k : Fin p → RecordSourceKind) (t : Fin p → ClockInterval H)
    (f : Fin p → Point d → ℝ) (hf : ∀ i, Measurable (f i))
    (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun i =>
      recordSourcePath S n (k i) (f i) ω (t i))) atTop id
      (runLaw M) (multivariateGaussian 0 (S.recordSourceCovMatrix k t f)) := by
  let : ∀ n, MeasurableSpace (Noise M n) := fun n => inferInstance
  let g i := S.recordSourceInitial (k i) (t i) (f i)
  let U i := S.recordSourceCurve (k i) (t i) (f i)
  have h i := S.recordSource_regular (k i) (t i) (f i) (hf i) (bf i)
  have hx n i := measurable_generalDrivingNoise S (t i) (g i) (U i) n (h i).1 (h i).2.2.1
  exact vector_clt_of_row_L2
    (x := fun n ω i => generalDrivingNoise S (t i) (g i) (U i) n ω)
    (y := fun n ω i => recordSourcePath S n (k i) (f i) ω (t i))
    (generalDrivingNoise_vector_clt S hrev hH t g U
      (fun i => (h i).1) (fun i => .of_bound (h i).1.aestronglyMeasurable _
        (ae_of_all _ (h i).2.1.choose_spec)) (fun i => (h i).2.2))
    hx (fun n i => ContinuousMap.measurable_iff_eval.mp
      (measurable_recordSourcePath S n (k i) (hf i)) (t i))
    (fun i => comparison S hrev (k i) (t i) (f i) (hf i) (bf i) (fun n => hx n i))

end ParticleReview.Batch
