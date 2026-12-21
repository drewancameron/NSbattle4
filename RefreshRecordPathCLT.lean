module

public import RefreshRecordTightness
public import RefreshRecordCLT
public import CountableRecordSourcePathCLT
import all JointRecordSourcePathCLT

/-! # Uniform path convergence of centered bounded Borel records (G4.68) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace NestedSampling.RefreshSchedule
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- One continuous vector law realizes the Gaussian limits of all mixed
time-coordinate evaluations of the given finite list of bounded Borel tests. -/
theorem fixedRecordPath_clt_of_borel (hrev : S.Reversible) {a : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (g : Fin a → Point d → ℝ) (hg : ∀ i, Measurable (g i))
    (bg : ∀ i, ∃ B : ℝ, ∀ x, |g i x| ≤ B) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      TendstoInDistribution (fun n ω => ContinuousMap.pi (fun i =>
        S.fixedRecordPath n hH (hg i) (bg i) ω)) atTop id (runLaw M.toSamplerData) Q.toMeasure ∧
      ∀ (p : ℕ) (t : Fin p → ClockInterval H) (i : Fin p → Fin a),
        (Q.map (pathEvaluation t i)).toMeasure = multivariateGaussian 0 (S.xiCovMatrix t (g ∘ i)) := by
  let L (p : ℕ) (t : Fin p → ClockInterval H) (i : Fin p → Fin a) :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin p)) :=
    ⟨multivariateGaussian 0 (S.xiCovMatrix t (g ∘ i)), inferInstance⟩
  obtain ⟨Q,hQ,he⟩ := exists_vectorPathLaw_of_coordinate_limits hH (runLaw M.toSamplerData)
    (fun n ω i => S.fixedRecordPath n hH (hg i) (bg i) ω)
    (fun n i => S.measurable_fixedRecordPath n hH (hg i) (bg i))
    (fun i => S.isTightMeasureSet_fixedRecordPath hrev hH (hg i) (bg i)) L
    (fun _ t i => S.centeredRecord_vector_clt_of_borel hrev hH t (g ∘ i)
      (fun j => hg (i j)) (fun j => bg (i j)))
  exact ⟨Q,hQ,fun p t i => congrArg Subtype.val (he p t i)⟩

/-- Initialization is represented by its constant path, so all three kinds
are evaluated on a single closed clock interval. -/
def recordSourcePath (n : ℕ) {H : ℝ} (hH : 0 ≤ H) (k : RecordSourceKind)
    {f : Point d → ℝ} (hf : Measurable f) (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    Noise M.toSamplerData n → C(ClockInterval H, ℝ) :=
  selectRecordSourcePath k ∘ S.fixedRecordSourceTuple n hH hf bf

@[simp] theorem recordSourcePath_apply (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (k : RecordSourceKind) {f : Point d → ℝ} (hf : Measurable f) (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B)
    (ω : Noise M.toSamplerData n) (t : ClockInterval H) :
    S.recordSourcePath n hH k hf bf ω t = S.recordSourceValue k t f n ω := by
  cases k with
  | record => rfl
  | initial => rfl
  | innovation => exact S.fixedInnovationPath_apply n hH hf bf ω t

theorem measurable_recordSourcePath (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (k : RecordSourceKind) {f : Point d → ℝ} (hf : Measurable f) (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    Measurable (S.recordSourcePath n hH k hf bf) :=
  (continuous_selectRecordSourcePath k).measurable.comp (S.measurable_fixedRecordSourceTuple n hH hf bf)

theorem isTightMeasureSet_recordSourcePath (hrev : S.Reversible) {H : ℝ} (hH : 0 ≤ H)
    (k : RecordSourceKind) {f : Point d → ℝ} (hf : Measurable f) (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    IsTightMeasureSet (range fun n => (runLaw M.toSamplerData n).map (S.recordSourcePath n hH k hf bf)) :=
  isTightMeasureSet_map_continuous_comp _ (fun n => S.measurable_fixedRecordSourceTuple n hH hf bf)
    (S.isTightMeasureSet_fixedRecordSourceTuple hrev hH hf bf) (continuous_selectRecordSourcePath k)

/-- G4.68 on scheduled rows. Each coordinate selects a record, an initial
value or an interpolated innovation with its own bounded Borel test. One
continuous path law realizes their joint Gaussian marginals. -/
theorem recordSourcePath_vector_clt (hrev : S.Reversible) {a : ℕ}
    {H : ℝ} (hH : 0 ≤ H) (k : Fin a → RecordSourceKind) (f : Fin a → Point d → ℝ)
    (hf : ∀ i, Measurable (f i)) (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      TendstoInDistribution (fun n ω => ContinuousMap.pi (fun i =>
        S.recordSourcePath n hH (k i) (hf i) (bf i) ω)) atTop id (runLaw M.toSamplerData) Q.toMeasure ∧
      ∀ (p : ℕ) (t : Fin p → ClockInterval H) (i : Fin p → Fin a),
        (Q.map (pathEvaluation t i)).toMeasure =
          multivariateGaussian 0 (S.recordSourceCovMatrix (k ∘ i) t (f ∘ i)) := by
  let L (p : ℕ) (t : Fin p → ClockInterval H) (i : Fin p → Fin a) :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin p)) :=
    ⟨multivariateGaussian 0 (S.recordSourceCovMatrix (k ∘ i) t (f ∘ i)), inferInstance⟩
  obtain ⟨Q,hQ,he⟩ := exists_vectorPathLaw_of_coordinate_limits hH (runLaw M.toSamplerData)
    (fun n ω i => S.recordSourcePath n hH (k i) (hf i) (bf i) ω)
    (fun n i => S.measurable_recordSourcePath n hH (k i) (hf i) (bf i))
    (fun i => S.isTightMeasureSet_recordSourcePath hrev hH (k i) (hf i) (bf i)) L (fun p t i => by
      simp only [recordSourcePath_apply]
      exact S.recordSourceValue_vector_clt hrev hH
        (k ∘ i) t (f ∘ i) (fun j => hf (i j)) (fun j => bf (i j)))
  exact ⟨Q,hQ,fun p t i => congrArg Subtype.val (he p t i)⟩

/-- The countable-product conclusion following G4.68. Each entry has the uniform
topology in time. Across the prescribed list the topology is the product topology,
and the bounded test envelope may depend on the coordinate. -/
theorem recordSourcePath_countable_clt (hrev : S.Reversible) {ι : Type*} [Countable ι]
    {H : ℝ} (hH : 0 ≤ H) (k : ι → RecordSourceKind) (f : ι → Point d → ℝ)
    (hf : ∀ i, Measurable (f i)) (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    ∃ Q : ProbabilityMeasure (ι → C(ClockInterval H, ℝ)),
      TendstoInDistribution (fun n ω i =>
        S.recordSourcePath n hH (k i) (hf i) (bf i) ω) atTop id (runLaw M.toSamplerData) Q.toMeasure ∧
      ∀ (p : ℕ) (t : Fin p → ClockInterval H) (i : Fin p → ι),
        (Q.map (productPathEvaluation t i)).toMeasure =
          multivariateGaussian 0 (S.recordSourceCovMatrix (k ∘ i) t (f ∘ i)) := by
  let L (p : ℕ) (t : Fin p → ClockInterval H) (i : Fin p → ι) :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin p)) :=
    ⟨multivariateGaussian 0 (S.recordSourceCovMatrix (k ∘ i) t (f ∘ i)), inferInstance⟩
  let μ := runLaw M.toSamplerData
  let X n (ω : Noise M.toSamplerData n) i := S.recordSourcePath n hH (k i) (hf i) (bf i) ω
  have hm (n i) : Measurable (fun ω => X n ω i) :=
    S.measurable_recordSourcePath n hH (k i) (hf i) (bf i)
  have hX n : Measurable (X n) := Measurable.of_eval (hm n)
  let P (n : ℕ) : ProbabilityMeasure (ι → C(ClockInterval H, ℝ)) := ⟨(μ n).map (X n), inferInstance⟩
  have ht : IsTightMeasureSet (range fun n => (P n).toMeasure) :=
    isTightMeasureSet_map_coordinates μ X hm
      (fun i => S.isTightMeasureSet_recordSourcePath hrev hH (k i) (hf i) (bf i))
  have hd (p t i) : Tendsto (fun n => (P n).map (productPathEvaluation t i)) atTop (𝓝 (L p t i)) := by
    have he (n) : (P n).map (productPathEvaluation t i) =
        (⟨(μ n).map (fun ω => WithLp.toLp 2 (fun j => X n ω (i j) (t j))), inferInstance⟩ :
          ProbabilityMeasure (EuclideanSpace ℝ (Fin p))) := by
      apply Subtype.ext
      exact Measure.map_map (continuous_productPathEvaluation t i).measurable (hX n)
    simp_rw [he]
    have hfdd : TendstoInDistribution (E := EuclideanSpace ℝ (Fin p))
        (fun n ω => WithLp.toLp 2 (fun j => X n ω (i j) (t j))) atTop id μ (L p t i).toMeasure := by
      simp only [X,recordSourcePath_apply]
      exact S.recordSourceValue_vector_clt hrev hH
        (k ∘ i) t (f ∘ i) (fun j => hf (i j)) (fun j => bf (i j))
    have h := hfdd.tendsto
    have hid : (⟨(L p t i).toMeasure.map id, inferInstance⟩ : ProbabilityMeasure _) = L p t i :=
      Subtype.ext Measure.map_id
    rwa [hid] at h
  obtain ⟨Q,hQ,he⟩ := exists_productPathLaw_of_tight_fdd hH P ht L hd
  refine ⟨Q, ⟨fun n => (hX n).aemeasurable, aemeasurable_id, ?_⟩,
    fun p t i => congrArg Subtype.val (he p t i)⟩
  have hid : (⟨Q.toMeasure.map id, inferInstance⟩ : ProbabilityMeasure _) = Q := Subtype.ext Measure.map_id
  rw [hid]
  exact hQ

end NestedSampling.RefreshSchedule
