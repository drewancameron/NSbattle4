module

public import ParticleBatchRecordCLT
public import FixedRecordPathCLT

/-! # Gaussian paths for fixed records and both sources

The two-death version of G4.68 on each finite list. All coordinates
share the same initialization, deletion orders and birth blocks.
The covariance uses the full ordered response in every record slot. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set NestedSampling
namespace ParticleReview.Batch
variable {d a : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ}

theorem isTightMeasureSet_recordSourcePath (hrev : S.Reversible) (hH : 0 ≤ H)
    (k : RecordSourceKind) {f : Point d → ℝ} (hf : Measurable f)
    (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    IsTightMeasureSet (range fun n => (runLaw M n).map (recordSourcePath S (H := H) n k f)) := by
  cases k with
  | record => exact isTightMeasureSet_fixedRecordPath S hrev hH hf bf
  | innovation => exact isTightMeasureSet_fixedInnovationPath S hH hf bf.choose_spec
  | initial =>
    let : ∀ n, MeasurableSpace (Noise M n) := fun n => inferInstance
    let z : ClockInterval H := ⟨0,le_rfl,hH⟩
    let F (g : C(ClockInterval H, ℝ)) := g.comp (ContinuousMap.const (ClockInterval H) z)
    have hc : Continuous F := ContinuousMap.continuous_precomp _
    have he n : recordSourcePath S (H := H) n .initial f = F ∘ fixedRecordPath S n f := by
      funext ω
      ext t
      change centeredRecord S n ω 0 f = polygon S n ω 0 f
      simpa only [time, Nat.cast_zero,zero_mul] using (polygon_time S n ω 0 f).symm
    simp_rw [he]
    exact isTightMeasureSet_map_continuous_comp (runLaw M)
      (fun n => measurable_fixedRecordPath S n hf)
      (isTightMeasureSet_fixedRecordPath S hrev hH hf bf) hc

/-- One law for any mixture of constant initial paths, paired innovation
polygons and centered record polygons with bounded Borel marks. -/
theorem recordSourcePath_clt (hrev : S.Reversible) (hH : 0 ≤ H)
    (k : Fin a → RecordSourceKind) (f : Fin a → Point d → ℝ) (hf : ∀ i, Measurable (f i))
    (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      TendstoInDistribution (fun n ω => ContinuousMap.pi (fun i =>
        recordSourcePath S n (k i) (f i) ω)) atTop id (runLaw M) Q.toMeasure ∧
      ∀ (p : ℕ) (t : Fin p → ClockInterval H) (i : Fin p → Fin a),
        (Q.map (pathEvaluation t i)).toMeasure =
          multivariateGaussian 0 (S.recordSourceCovMatrix (k ∘ i) t (f ∘ i)) := by
  let : ∀ n, MeasurableSpace (Noise M n) := fun n => inferInstance
  let L (p : ℕ) (t : Fin p → ClockInterval H) (i : Fin p → Fin a) :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin p)) :=
    ⟨multivariateGaussian 0 (S.recordSourceCovMatrix (k ∘ i) t (f ∘ i)), inferInstance⟩
  obtain ⟨Q,hQ,he⟩ := exists_vectorPathLaw_of_coordinate_limits hH (runLaw M)
    (fun n ω i => recordSourcePath S n (k i) (f i) ω)
    (fun n i => measurable_recordSourcePath S n (k i) (hf i))
    (fun i => isTightMeasureSet_recordSourcePath S hrev hH (k i) (hf i) (bf i)) L
    (fun _ t i => recordSource_vector_clt S hrev hH (k ∘ i) t (f ∘ i)
      (fun j => hf (i j)) (fun j => bf (i j)))
  exact ⟨Q,hQ,fun p t i => congrArg Subtype.val (he p t i)⟩

/-- Two simultaneous deaths with the logarithmic mesh and discrete center.
The covariance is the same as for one death at a time. -/
theorem fixedRecordPath_clt (hrev : S.Reversible) (hH : 0 ≤ H)
    (f : Fin a → Point d → ℝ) (hf : ∀ i, Measurable (f i))
    (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      TendstoInDistribution (fun n ω => ContinuousMap.pi (fun i =>
        fixedRecordPath S n (H := H) (f i) ω)) atTop id (runLaw M) Q.toMeasure ∧
      ∀ (p : ℕ) (t : Fin p → ClockInterval H) (i : Fin p → Fin a),
        (Q.map (pathEvaluation t i)).toMeasure = multivariateGaussian 0 (S.xiCovMatrix t (f ∘ i)) :=
  recordSourcePath_clt S hrev hH (fun _ => .record) f hf bf

end ParticleReview.Batch
