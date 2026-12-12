module

public import FixedPathIdentification
public import FixedRecordPathTightness

/-! # The continuous fixed-coordinate record CLT (G4.68) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace NestedSampling

/-- Package tight scalar paths into a finite vector and identify its full weak
limit from the laws of mixed time-coordinate evaluations on the original rows. -/
theorem exists_vectorPathLaw_of_coordinate_limits {H : ℝ} (hH : 0 ≤ H) {m : ℕ}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)]
    (X : ∀ n, Ω n → Fin m → C(ClockInterval H, ℝ))
    (hm : ∀ n i, Measurable fun ω => X n ω i)
    (ht : ∀ i, IsTightMeasureSet (range fun n => (μ n).map (fun ω => X n ω i)))
    (L : (p : ℕ) → (Fin p → ClockInterval H) → (Fin p → Fin m) →
      ProbabilityMeasure (EuclideanSpace ℝ (Fin p)))
    (hd : ∀ p t i, TendstoInDistribution (E := EuclideanSpace ℝ (Fin p)) (fun n ω => WithLp.toLp 2 (fun j => X n ω (i j) (t j)))
      atTop id μ (L p t i).toMeasure) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin m)),
      TendstoInDistribution (E := LimitPaths H (Fin m)) (fun n ω => ContinuousMap.pi (X n ω)) atTop id μ Q.toMeasure ∧
      ∀ p t i, Q.map (pathEvaluation t i) = L p t i := by
  let V n := ContinuousMap.pi ∘ X n
  have hV (n) : Measurable (V n) := continuous_pi_fixedPaths.measurable.comp (Measurable.of_eval (hm n))
  let P (n : ℕ) : ProbabilityMeasure (LimitPaths H (Fin m)) := ⟨(μ n).map (V n), inferInstance⟩
  have hT : IsTightMeasureSet (range fun n => (P n).toMeasure) :=
    isTightMeasureSet_map_continuous_comp μ (fun n => Measurable.of_eval (hm n))
      (isTightMeasureSet_map_coordinates μ X hm ht) continuous_pi_fixedPaths
  have hL (p t i) : Tendsto (fun n => (P n).map (pathEvaluation t i)) atTop (𝓝 (L p t i)) := by
    have he (n) : (P n).map (pathEvaluation t i) =
        (⟨(μ n).map (fun ω => WithLp.toLp 2 (fun j => X n ω (i j) (t j))), inferInstance⟩ :
          ProbabilityMeasure (EuclideanSpace ℝ (Fin p))) := by
      apply Subtype.ext
      exact Measure.map_map (continuous_pathEvaluation t i).measurable (hV n)
    simp_rw [he]
    have h := (hd p t i).tendsto
    have hid : (⟨(L p t i).toMeasure.map id, inferInstance⟩ : ProbabilityMeasure _) = L p t i :=
      Subtype.ext Measure.map_id
    rwa [hid] at h
  obtain ⟨Q,hQ,he⟩ := exists_fixedPathLaw_of_tight_fdd hH P hT L hL
  refine ⟨Q, ⟨fun n => (hV n).aemeasurable, aemeasurable_id, ?_⟩, he⟩
  have hid : (⟨Q.toMeasure.map id, inferInstance⟩ : ProbabilityMeasure _) = Q := Subtype.ext Measure.map_id
  rw [hid]
  exact hQ

/-- Tightness of the physical centered record for one fixed bounded Borel test. -/
theorem isTightMeasureSet_fixedRecordPath {d : ℕ} (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    IsTightMeasureSet (range fun n => (runLaw M.toSamplerData n).map (fixedRecordPath M n hH hf bf)) :=
  isTightMeasureSet_map_continuous_comp (X := fun n => fixedRecordSourceTuple M n hH hf bf)
    (f := fun x : FixedRecordSourceTuple H => x.2.1) _ (fun n => measurable_fixedRecordSourceTuple M n hH hf bf)
    (isTightMeasureSet_fixedRecordSourceTuple M hH hf bf)
    (continuous_fst.comp continuous_snd : Continuous (fun x : FixedRecordSourceTuple H => x.2.1))

/-- The fixed-record part of G4.68. The same limiting probability on continuous
vector paths realizes the Gaussian laws of all finite coordinate-time evaluations. -/
theorem fixedRecordPath_clt_of_mem_physicalWordSpan {d l a : ℕ} (M : Model d)
    {F : Fin l → Point d → ℝ} (hF : ∀ i, Continuous (F i))
    (bF : ∀ i, ∃ B : ℝ, ∀ x, |F i x| ≤ B) (i₁ : Fin l) (h₁ : F i₁ = fun _ => 1)
    {H : ℝ} (hH : 0 ≤ H) (g : Fin a → Point d → ℝ) (hg : ∀ i, g i ∈ physicalWordSpan M F) :
    let props := fun i => physicalWordSpan_measurable_bound M (fun j => (hF j).measurable) bF (hg i)
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      TendstoInDistribution (fun n ω => ContinuousMap.pi (fun i =>
        fixedRecordPath M n hH (props i).1 (props i).2 ω)) atTop id (runLaw M.toSamplerData) Q.toMeasure ∧
      ∀ (p : ℕ) (t : Fin p → ClockInterval H) (i : Fin p → Fin a),
        (Q.map (pathEvaluation t i)).toMeasure = multivariateGaussian 0 (xiCovMatrix M t (g ∘ i)) := by
  intro props
  let L (p : ℕ) (t : Fin p → ClockInterval H) (i : Fin p → Fin a) :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin p)) := ⟨multivariateGaussian 0 (xiCovMatrix M t (g ∘ i)), inferInstance⟩
  obtain ⟨Q,hQ,he⟩ := exists_vectorPathLaw_of_coordinate_limits hH (runLaw M.toSamplerData)
    (fun n ω i => fixedRecordPath M n hH (props i).1 (props i).2 ω)
    (fun n i => measurable_fixedRecordPath M n hH (props i).1 (props i).2)
    (fun i => isTightMeasureSet_fixedRecordPath M hH (props i).1 (props i).2) L
    (fun _ t i => centeredRecord_vector_clt_of_mem_physicalWordSpan M hF bF i₁ h₁ hH t
      (g ∘ i) (fun j => hg (i j)))
  exact ⟨Q,hQ,fun p t i => congrArg Subtype.val (he p t i)⟩

end NestedSampling
