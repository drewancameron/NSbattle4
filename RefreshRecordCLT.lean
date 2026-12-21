module

public import RefreshComparison
public import RefreshRecordTransfer
public import RefreshObservations
public import RecordCutFiniteCLT
import MovingCutTimeModulus

/-! # Finite-dimensional Gaussian limits for scheduled bounded Borel records

Each coordinate has its own test and terminal time on the closed horizon.
The same row gives the initialization, centered records and birth innovations.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
namespace NestedSampling.RefreshSchedule
variable {d p : ℕ} {M : Model d} (S : RefreshSchedule M) (hrev : S.Reversible)
include hrev

/-- G4.66–68 including all cross terms between the three kinds of coordinates. -/
theorem recordSourceValue_vector_clt {H : ℝ} (hH : 0 ≤ H) (k : Fin p → RecordSourceKind)
    (t : Fin p → ClockInterval H) (f : Fin p → Point d → ℝ)
    (hf : ∀ i, Measurable (f i)) (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun i =>
      S.recordSourceValue (k i) (t i) (f i) n ω)) atTop id
      (runLaw M.toSamplerData) (multivariateGaussian 0 (S.recordSourceCovMatrix k t f)) :=
  S.recordSourceValue_vector_clt_of_comparison hrev hH k t f hf bf
    (fun i _ => S.recordComparisonError_tendsto_of_borel hrev (t i).2 (hf i) (bf i).choose_spec)

/-- G4.66–67 for the centered records, with the full ordered backward response
in both covariance slots. The terminal times and tests may repeat. -/
theorem centeredRecord_vector_clt_of_borel {H : ℝ} (hH : 0 ≤ H)
    (t : Fin p → ClockInterval H) (f : Fin p → Point d → ℝ)
    (hf : ∀ i, Measurable (f i)) (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun i => S.centeredRecord n ω (t i) (f i)))
      atTop id (runLaw M.toSamplerData) (multivariateGaussian 0 (S.xiCovMatrix t f)) :=
  S.recordSourceValue_vector_clt hrev hH (fun _ => .record) t f hf bf

theorem xiCovMatrix_posSemidef {H : ℝ} (hH : 0 ≤ H)
    (t : Fin p → ClockInterval H) (f : Fin p → Point d → ℝ)
    (hf : ∀ i, Measurable (f i)) (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    (S.xiCovMatrix t f).PosSemidef :=
  S.recordSourceCovMatrix_posSemidef hrev hH (fun _ => .record) t f hf bf

omit hrev
variable {m l : ℕ}

/-- A deterministic time turns a moving cut into a single Borel record test. -/
def recordCutTest (F : RefreshTests M S.moves m l) (t : ℝ) : Fin m ⊕ Fin l → Point d → ℝ
  | .inl i => F.record i
  | .inr i => cutTest M (r t) (F.base i)

theorem recordCutTest_measurable_bound (F : RefreshTests M S.moves m l)
    (t : ℝ) (i : Fin m ⊕ Fin l) :
    Measurable (S.recordCutTest F t i) ∧ ∃ B : ℝ, ∀ x, |S.recordCutTest F t i x| ≤ B := by
  cases i with
  | inl j => exact F.record_measurable_bound S.markov_moves j
  | inr j =>
    obtain ⟨B,hb⟩ := F.bounded_base j
    obtain ⟨hm,h⟩ := movingCut_test_bound M (F.continuous_base j).measurable hb (r t)
    exact ⟨hm,B,h⟩

theorem fluctuation_recordCut_eq_centeredRecord (F : RefreshTests M S.moves m l)
    (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) (i : Fin m ⊕ Fin l) :
    S.fluctuation F n ω t (recordCutCoord i) = S.centeredRecord n ω t (S.recordCutTest F t i) := by
  cases i with
  | inl j => rfl
  | inr j => simp only [recordCutCoord,recordCutTest,fluctuation,observation,centre,
      centeredRecord,fluidRecordMean_cutTest]

theorem limitCov_recordCut (F : RefreshTests M S.moves m l) (s : ℝ) (i : Fin m ⊕ Fin l)
    (t : ℝ) (j : Fin m ⊕ Fin l) :
    refreshLimitCov M S.moves F s (recordCutCoord i) t (recordCutCoord j) =
      refreshXiCov M S.moves s (S.recordCutTest F s i) t (S.recordCutTest F t j) := by
  cases i <;> cases j <;> rfl

include hrev

/-- Joint limit of any list of record and moving-cut evaluations on the closed horizon. -/
theorem fluctuation_recordCut_vector_clt (F : RefreshTests M S.moves m l) {H : ℝ} (hH : 0 ≤ H)
    (t : Fin p → ClockInterval H) (i : Fin p → Fin m ⊕ Fin l) :
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun j =>
      S.fluctuation F n ω (t j) (recordCutCoord (i j)))) atTop id (runLaw M.toSamplerData)
      (multivariateGaussian 0 (Matrix.of fun a b : Fin p =>
        refreshLimitCov M S.moves F (t a) (recordCutCoord (i a)) (t b) (recordCutCoord (i b)))) := by
  simp only [S.fluctuation_recordCut_eq_centeredRecord,S.limitCov_recordCut]
  have h j := S.recordCutTest_measurable_bound F (t j) (i j)
  exact S.centeredRecord_vector_clt_of_borel hrev hH t (fun j => S.recordCutTest F (t j) (i j))
    (fun j => (h j).1) (fun j => (h j).2)

end NestedSampling.RefreshSchedule
