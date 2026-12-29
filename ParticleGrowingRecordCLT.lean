module

public import ParticleGrowingVolterra
public import ParticleGrowingLocalDrift
public import ParticleGrowingDriving
public import ParticleGrowingPolygon
public import ParticleGrowingVariance
public import RefreshRecordTransfer

/-! # Finite projections of growing-batch records and their sources

G4.60–66 with a fixed prior-reversible schedule. Records are compared
against the ordered backward field. Initial coordinates need no
comparison and interpolated innovations cost at most one extra batch. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set NestedSampling
open scoped Topology
namespace ParticleReview.Growing
variable {d p : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ}

namespace Wide

theorem integratedRecordResidual_tendsto (hrev : S.Reversible) (K : ∀ n, Width n)
    (hw : RootBound K) (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    Tendsto (fun n => lpNorm (supError H (fun ω v => integratedRecordResidual S (K n) ω v f))
      2 (runLaw M (K n))) atTop (𝓝 0) :=
  (integratedRecordResidual_tendsto_of_local S K hw.fraction_tendsto hrev hH hf hb
    (localDriftConvergence_of_borel S K hw hrev H hf hb)).1

theorem recordComparisonError_tendsto (hrev : S.Reversible) (K : ∀ n, Width n)
    (hw : RootBound K)
    {t : ℝ} (ht : t ∈ Icc 0 H) {f : Point d → ℝ} (hf : Measurable f)
    {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    Tendsto (fun n => lpNorm (fun ω => recordComparisonError S (K n) ω t f) 2
      (runLaw M (K n))) atTop (𝓝 0) :=
  recordComparisonError_tendsto_of_local S K hw.fraction_tendsto hrev
    (localDriftConvergence_of_borel S K hw hrev H) ht hf hb

end Wide

theorem integratedRecordResidual_tendsto (hrev : S.Reversible) (K : ∀ n, Width n)
    (hw : Tendsto (fun n => (width (K n) : ℝ) / Real.sqrt (population n)) atTop (𝓝 0)) (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    Tendsto (fun n => lpNorm (supError H (fun ω v => integratedRecordResidual S (K n) ω v f))
      2 (runLaw M (K n))) atTop (𝓝 0) :=
  Wide.integratedRecordResidual_tendsto S hrev K (.of_tendsto hw) hH hf hb

theorem recordComparisonError_tendsto (hrev : S.Reversible) (K : ∀ n, Width n)
    (hw : Tendsto (fun n => (width (K n) : ℝ) / Real.sqrt (population n)) atTop (𝓝 0))
    {t : ℝ} (ht : t ∈ Icc 0 H) {f : Point d → ℝ} (hf : Measurable f)
    {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    Tendsto (fun n => lpNorm (fun ω => recordComparisonError S (K n) ω t f) 2
      (runLaw M (K n))) atTop (𝓝 0) :=
  Wide.recordComparisonError_tendsto S hrev K (.of_tendsto hw) ht hf hb

/-- Pick a record polygon, the initial empirical fluctuation held
constant, or the polygon of batch innovations, on the same row. -/
def recordSourcePath {r : ℕ} (n : Width r) (k : RecordSourceKind) (f : Point d → ℝ) (ω : Noise M n) :
    C(ClockInterval H, ℝ) :=
  match k with
  | .record => fixedRecordPath S n f ω
  | .initial => ContinuousMap.const _ (centeredRecord S n ω 0 f)
  | .innovation => fixedInnovationPath S n f ω

theorem measurable_recordSourcePath {r : ℕ} (n : Width r) (k : RecordSourceKind)
    {f : Point d → ℝ} (hf : Measurable f) :
    Measurable (recordSourcePath S (H := H) n k f) := by
  cases k with
  | record => exact measurable_fixedRecordPath S n hf
  | innovation => exact measurable_fixedInnovationPath S n hf
  | initial =>
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact measurable_const.mul ((measurable_recordMean S n 0 hf).sub_const _)

namespace Wide

private theorem comparison (hrev : S.Reversible) (K : ∀ n, Width n)
    (hw : RootBound K)
    (k : RecordSourceKind) (t : ClockInterval H) (f : Point d → ℝ)
    (hf : Measurable f) (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B)
    (hm : ∀ n, Measurable (generalDrivingNoise S t (S.recordSourceInitial k t f)
      (S.recordSourceCurve k t f) (K n))) :
    let E (n : ℕ) (ω : Noise M (K n)) := recordSourcePath S (K n) k f ω t -
      generalDrivingNoise S t (S.recordSourceInitial k t f) (S.recordSourceCurve k t f) (K n) ω
    (∀ n, MemLp (E n) 2 (runLaw M (K n))) ∧
      Tendsto (fun n => lpNorm (E n) 2 (runLaw M (K n))) atTop (𝓝 0) := by
  have hmeas (n) := (ContinuousMap.measurable_iff_eval.mp
    (measurable_recordSourcePath S (K n) k hf) t).sub (hm n)
  obtain ⟨B,hb⟩ := bf
  cases k with
  | record =>
    intro E
    refine ⟨fun n => ?_, recordComparisonError_tendsto S hrev K hw t.2 hf hb⟩
    exact MemLp.of_bound (hmeas n).aestronglyMeasurable _ (ae_of_all _ fun ω =>
      (abs_sub ..).trans (add_le_add (abs_polygon_le S (K n) ω t.2 hf hb)
        (abs_backwardNoise_le S (K n) ω t.2 hb)))
  | initial =>
    simp [recordSourcePath,RefreshSchedule.recordSourceInitial,RefreshSchedule.recordSourceCurve,
      generalDrivingNoise,batchInnovation,innovation,prediction_zero]
  | innovation =>
    intro E
    have he (n) : E n = fractionalInnovation S (K n) t f := by
      funext ω
      simp only [E,recordSourcePath,fixedInnovationPath,ContinuousMap.coe_mk,
        RefreshSchedule.recordSourceInitial,RefreshSchedule.recordSourceCurve,generalDrivingNoise,
        centeredRecord_zero,Finset.sum_const_zero,zero_div,integral_zero,sub_zero,mul_zero,zero_add]
      rw [sum_cellWeight (K n) t.2.1 (Nat.lt_succ_of_le (completed_mono (K n) t.2.2))
        (fun i => batchInnovation S (K n) i f ω), add_div, add_sub_cancel_left]
      rfl
    simp_rw [he]
    exact fractionalInnovation_tendsto S K hw.fraction_tendsto t.2.1 hf hb

theorem recordSource_vector_clt (hrev : S.Reversible) (K : ∀ n, Width n)
    (hw : RootBound K)
    (hH : 0 ≤ H) (k : Fin p → RecordSourceKind) (t : Fin p → ClockInterval H)
    (f : Fin p → Point d → ℝ) (hf : ∀ i, Measurable (f i))
    (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun i =>
      recordSourcePath S (K n) (k i) (f i) ω (t i))) atTop id
      (fun n => runLaw M (K n)) (multivariateGaussian 0 (S.recordSourceCovMatrix k t f)) := by
  let : ∀ n : ℕ, MeasurableSpace (Noise M (K n)) := fun n => inferInstance
  let g i := S.recordSourceInitial (k i) (t i) (f i)
  let U i := S.recordSourceCurve (k i) (t i) (f i)
  have h i := S.recordSource_regular (k i) (t i) (f i) (hf i) (bf i)
  have hx n i := measurable_generalDrivingNoise S (t i) (g i) (U i) (K n) (h i).1 (h i).2.2.1
  exact vector_clt_of_row_L2
    (x := fun n ω i => generalDrivingNoise S (t i) (g i) (U i) (K n) ω)
    (y := fun n ω i => recordSourcePath S (K n) (k i) (f i) ω (t i))
    (generalDrivingNoise_vector_clt S hrev K hw.fraction_tendsto hH t g U
      (fun i => (h i).1) (fun i => .of_bound (h i).1.aestronglyMeasurable _
        (ae_of_all _ (h i).2.1.choose_spec)) (fun i => (h i).2.2))
    hx (fun n i => ContinuousMap.measurable_iff_eval.mp
      (measurable_recordSourcePath S (K n) (k i) (hf i)) (t i))
    (fun i => comparison S hrev K hw (k i) (t i) (f i) (hf i) (bf i) (fun n => hx n i))

end Wide

theorem recordSource_vector_clt (hrev : S.Reversible) (K : ∀ n, Width n)
    (hw : Tendsto (fun n => (width (K n) : ℝ) / Real.sqrt (population n)) atTop (𝓝 0))
    (hH : 0 ≤ H) (k : Fin p → RecordSourceKind) (t : Fin p → ClockInterval H)
    (f : Fin p → Point d → ℝ) (hf : ∀ i, Measurable (f i))
    (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun i =>
      recordSourcePath S (K n) (k i) (f i) ω (t i))) atTop id
      (fun n => runLaw M (K n)) (multivariateGaussian 0 (S.recordSourceCovMatrix k t f)) :=
  Wide.recordSource_vector_clt S hrev K (.of_tendsto hw) hH k t f hf bf

end ParticleReview.Growing
