module

public import JointRecordSourceFiniteCLT
public import FixedRecordPathCLT

/-! # Joint uniform path CLT with the initialization and interpolated innovations (G4.68) -/

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory Filter
namespace NestedSampling
variable {d : ℕ}

def selectRecordSourcePath {H : ℝ} (k : RecordSourceKind)
    (x : FixedRecordSourceTuple H) : C(ClockInterval H, ℝ) :=
  match k with
  | .initial => ContinuousMap.const _ x.1
  | .record => x.2.1
  | .innovation => x.2.2.1

private theorem continuous_selectRecordSourcePath {H : ℝ} (k : RecordSourceKind) :
    Continuous (selectRecordSourcePath (H := H) k) := by
  cases k with
  | initial => exact ContinuousMap.continuous_const'.comp continuous_fst
  | record => exact continuous_fst.comp continuous_snd
  | innovation => exact (continuous_fst.comp continuous_snd).comp continuous_snd

/-- Initialization is represented by its constant path, so all three kinds
are evaluated on a single closed clock interval. -/
def recordSourcePath (M : Model d) (n : ℕ) {H : ℝ} (hH : 0 ≤ H) (k : RecordSourceKind)
    {f : Point d → ℝ} (hf : Measurable f) (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    Noise M.toSamplerData n → C(ClockInterval H, ℝ) :=
  selectRecordSourcePath k ∘ fixedRecordSourceTuple M n hH hf bf

@[simp] theorem recordSourcePath_apply (M : Model d) (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (k : RecordSourceKind) {f : Point d → ℝ} (hf : Measurable f) (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B)
    (ω : Noise M.toSamplerData n) (t : ClockInterval H) :
    recordSourcePath M n hH k hf bf ω t = recordSourceValue M k t f n ω := by
  cases k with
  | record => rfl
  | initial => rfl
  | innovation => exact fixedInnovationPath_apply M n hH hf bf ω t

theorem measurable_recordSourcePath (M : Model d) (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (k : RecordSourceKind) {f : Point d → ℝ} (hf : Measurable f) (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    Measurable (recordSourcePath M n hH k hf bf) :=
  (continuous_selectRecordSourcePath k).measurable.comp (measurable_fixedRecordSourceTuple M n hH hf bf)

theorem isTightMeasureSet_recordSourcePath (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    (k : RecordSourceKind) {f : Point d → ℝ} (hf : Measurable f) (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    IsTightMeasureSet (range fun n => (runLaw M.toSamplerData n).map (recordSourcePath M n hH k hf bf)) :=
  isTightMeasureSet_map_continuous_comp _ (fun n => measurable_fixedRecordSourceTuple M n hH hf bf)
    (isTightMeasureSet_fixedRecordSourceTuple M hH hf bf) (continuous_selectRecordSourcePath k)

/-- G4.68 on the actual rows. Each coordinate can independently select a fixed
word-span record, a bounded Borel initial test, or a bounded Borel interpolated
innovation. One continuous path law realizes their joint Gaussian marginals. -/
theorem recordSourcePath_vector_clt {a l : ℕ} (M : Model d)
    {F : Fin l → Point d → ℝ} (hF : ∀ i, Continuous (F i))
    (bF : ∀ i, ∃ B : ℝ, ∀ x, |F i x| ≤ B) (i₁ : Fin l) (h₁ : F i₁ = fun _ => 1)
    {H : ℝ} (hH : 0 ≤ H) (k : Fin a → RecordSourceKind) (f : Fin a → Point d → ℝ)
    (hf : ∀ i, Measurable (f i)) (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B)
    (hspan : ∀ i, k i = .record → f i ∈ physicalWordSpan M F) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      TendstoInDistribution (fun n ω => ContinuousMap.pi (fun i =>
        recordSourcePath M n hH (k i) (hf i) (bf i) ω)) atTop id (runLaw M.toSamplerData) Q.toMeasure ∧
      ∀ (p : ℕ) (t : Fin p → ClockInterval H) (i : Fin p → Fin a),
        (Q.map (pathEvaluation t i)).toMeasure =
          multivariateGaussian 0 (recordSourceCovMatrix M (k ∘ i) t (f ∘ i)) := by
  let L (p : ℕ) (t : Fin p → ClockInterval H) (i : Fin p → Fin a) :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin p)) :=
    ⟨multivariateGaussian 0 (recordSourceCovMatrix M (k ∘ i) t (f ∘ i)), inferInstance⟩
  obtain ⟨Q,hQ,he⟩ := exists_vectorPathLaw_of_coordinate_limits hH (runLaw M.toSamplerData)
    (fun n ω i => recordSourcePath M n hH (k i) (hf i) (bf i) ω)
    (fun n i => measurable_recordSourcePath M n hH (k i) (hf i) (bf i))
    (fun i => isTightMeasureSet_recordSourcePath M hH (k i) (hf i) (bf i)) L (fun p t i => by
      simp only [recordSourcePath_apply]
      exact recordSourceValue_vector_clt M hF bF i₁ h₁ hH
        (k ∘ i) t (f ∘ i) (fun j => hf (i j)) (fun j => bf (i j)) (fun j => hspan (i j)))
  exact ⟨Q,hQ,fun p t i => congrArg Subtype.val (he p t i)⟩

end NestedSampling
