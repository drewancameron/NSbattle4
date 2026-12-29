module

public import ParticleGrowingRecordCLT
public import ParticleGrowingPolygonTightness
public import FixedRecordPathCLT

/-! # Gaussian paths for fixed records and both sources

The growing-batch version of G4.68 on each finite list. All coordinates
share the same initialization, deletion orders and birth blocks.
The covariance uses the full ordered response in every record slot. -/

@[expose] public section
noncomputable section
open scoped Topology
open MeasureTheory ProbabilityTheory Filter Set NestedSampling
namespace ParticleReview.Growing
variable {d a : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ}

namespace Wide

theorem isTightMeasureSet_recordSourcePath (hrev : S.Reversible) (K : ∀ n, Width n)
    (hw : RootBound K) (hH : 0 ≤ H)
    (k : RecordSourceKind) {f : Point d → ℝ} (hf : Measurable f)
    (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    IsTightMeasureSet (range fun n => (runLaw M (K n)).map (recordSourcePath S (H := H) (K n) k f)) := by
  cases k with
  | record => exact isTightMeasureSet_fixedRecordPath S hrev K hw.fraction_tendsto hH hf bf
  | innovation => exact isTightMeasureSet_fixedInnovationPath S K hH hf bf.choose_spec
  | initial =>
    let : ∀ n : ℕ, MeasurableSpace (Noise M (K n)) := fun n => inferInstance
    let z : ClockInterval H := ⟨0,le_rfl,hH⟩
    let F (g : C(ClockInterval H, ℝ)) := g.comp (ContinuousMap.const (ClockInterval H) z)
    have hc : Continuous F := ContinuousMap.continuous_precomp _
    have he n : recordSourcePath S (H := H) (K n) .initial f = F ∘ fixedRecordPath S (K n) f := by
      funext ω
      ext t
      change centeredRecord S (K n) ω 0 f = polygon S (K n) ω 0 f
      simpa only [time, Nat.cast_zero,zero_mul] using (polygon_time S (K n) ω 0 f).symm
    simp_rw [he]
    exact isTightMeasureSet_map_continuous_comp (fun n => runLaw M (K n))
      (fun n => measurable_fixedRecordPath S (K n) hf)
      (isTightMeasureSet_fixedRecordPath S hrev K hw.fraction_tendsto hH hf bf) hc

/-- One law for any mixture of constant initial paths, batch innovation
polygons and centered record polygons with bounded Borel marks. -/
theorem recordSourcePath_clt (hrev : S.Reversible) (K : ∀ n, Width n)
    (hw : RootBound K) (hH : 0 ≤ H)
    (k : Fin a → RecordSourceKind) (f : Fin a → Point d → ℝ) (hf : ∀ i, Measurable (f i))
    (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      TendstoInDistribution (fun n ω => ContinuousMap.pi (fun i =>
        recordSourcePath S (K n) (k i) (f i) ω)) atTop id (fun n => runLaw M (K n)) Q.toMeasure ∧
      ∀ (p : ℕ) (t : Fin p → ClockInterval H) (i : Fin p → Fin a),
        (Q.map (pathEvaluation t i)).toMeasure =
          multivariateGaussian 0 (S.recordSourceCovMatrix (k ∘ i) t (f ∘ i)) := by
  let : ∀ n : ℕ, MeasurableSpace (Noise M (K n)) := fun n => inferInstance
  let L (p : ℕ) (t : Fin p → ClockInterval H) (i : Fin p → Fin a) :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin p)) :=
    ⟨multivariateGaussian 0 (S.recordSourceCovMatrix (k ∘ i) t (f ∘ i)), inferInstance⟩
  obtain ⟨Q,hQ,he⟩ := exists_vectorPathLaw_of_coordinate_limits hH (fun n => runLaw M (K n))
    (fun n ω i => recordSourcePath S (K n) (k i) (f i) ω)
    (fun n i => measurable_recordSourcePath S (K n) (k i) (hf i))
    (fun i => isTightMeasureSet_recordSourcePath S hrev K hw hH (k i) (hf i) (bf i)) L
    (fun _ t i => recordSource_vector_clt S hrev K hw hH (k ∘ i) t (f ∘ i)
      (fun j => hf (i j)) (fun j => bf (i j)))
  exact ⟨Q,hQ,fun p t i => congrArg Subtype.val (he p t i)⟩

/-- Growing batches with the logarithmic mesh and discrete center.
The covariance is the same as for one death at a time. -/
theorem fixedRecordPath_clt (hrev : S.Reversible) (K : ∀ n, Width n)
    (hw : RootBound K) (hH : 0 ≤ H)
    (f : Fin a → Point d → ℝ) (hf : ∀ i, Measurable (f i))
    (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      TendstoInDistribution (fun n ω => ContinuousMap.pi (fun i =>
        fixedRecordPath S (K n) (H := H) (f i) ω)) atTop id (fun n => runLaw M (K n)) Q.toMeasure ∧
      ∀ (p : ℕ) (t : Fin p → ClockInterval H) (i : Fin p → Fin a),
        (Q.map (pathEvaluation t i)).toMeasure = multivariateGaussian 0 (S.xiCovMatrix t (f ∘ i)) :=
  recordSourcePath_clt S hrev K hw hH (fun _ => .record) f hf bf

end Wide

theorem isTightMeasureSet_recordSourcePath (hrev : S.Reversible) (K : ∀ n, Width n)
    (hw : Tendsto (fun n => (width (K n) : ℝ) / Real.sqrt (population n)) atTop (𝓝 0)) (hH : 0 ≤ H)
    (k : RecordSourceKind) {f : Point d → ℝ} (hf : Measurable f)
    (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    IsTightMeasureSet (range fun n => (runLaw M (K n)).map (recordSourcePath S (H := H) (K n) k f)) :=
  Wide.isTightMeasureSet_recordSourcePath S hrev K (.of_tendsto hw) hH k hf bf

theorem recordSourcePath_clt (hrev : S.Reversible) (K : ∀ n, Width n)
    (hw : Tendsto (fun n => (width (K n) : ℝ) / Real.sqrt (population n)) atTop (𝓝 0)) (hH : 0 ≤ H)
    (k : Fin a → RecordSourceKind) (f : Fin a → Point d → ℝ) (hf : ∀ i, Measurable (f i))
    (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      TendstoInDistribution (fun n ω => ContinuousMap.pi (fun i =>
        recordSourcePath S (K n) (k i) (f i) ω)) atTop id (fun n => runLaw M (K n)) Q.toMeasure ∧
      ∀ (p : ℕ) (t : Fin p → ClockInterval H) (i : Fin p → Fin a),
        (Q.map (pathEvaluation t i)).toMeasure =
          multivariateGaussian 0 (S.recordSourceCovMatrix (k ∘ i) t (f ∘ i)) :=
  Wide.recordSourcePath_clt S hrev K (.of_tendsto hw) hH k f hf bf

theorem fixedRecordPath_clt (hrev : S.Reversible) (K : ∀ n, Width n)
    (hw : Tendsto (fun n => (width (K n) : ℝ) / Real.sqrt (population n)) atTop (𝓝 0)) (hH : 0 ≤ H)
    (f : Fin a → Point d → ℝ) (hf : ∀ i, Measurable (f i))
    (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      TendstoInDistribution (fun n ω => ContinuousMap.pi (fun i =>
        fixedRecordPath S (K n) (H := H) (f i) ω)) atTop id (fun n => runLaw M (K n)) Q.toMeasure ∧
      ∀ (p : ℕ) (t : Fin p → ClockInterval H) (i : Fin p → Fin a),
        (Q.map (pathEvaluation t i)).toMeasure = multivariateGaussian 0 (S.xiCovMatrix t (f ∘ i)) :=
  Wide.fixedRecordPath_clt S hrev K (.of_tendsto hw) hH f hf bf

end ParticleReview.Growing
