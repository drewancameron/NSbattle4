module

public import ParticleRawSourceApproxCut
public import ParticleRawLiveTransfer

/-! # Continuous source paths for the adaptive observation projection

The source polygon is formed from the actual records and moving cuts.
The anchored live projection then gives continuous paths even if the
coefficient itself has no limit at the initial mass.
-/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace ParticleReview
variable {d m l : ℕ} (M : Model d) (F : Tests M m l) (A : AdaptiveRule M) {H κ : ℝ}

/-- The source list has unit weight in every entry, so its physical
observations are precisely the record and cut observations. -/
theorem rawSourceTests_physical :
    A.physicalValue (rawSourceTests M F) =
      A.recordCutValue (fun j => (rawSourceTests M F j).basis) := by
  funext n ω t j
  unfold AdaptiveRule.physicalValue AdaptiveRule.physicalObservation AdaptiveRule.recordCutValue
    rawSourceTests
  dsimp only
  cases fullSourceList m l j <;> rfl

theorem rawSourceTests_cut (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) (i : Fin l) :
    A.physicalValue (rawSourceTests M F) n ω t (Fin.natAdd (m+1) i) =
      A.centeredRecord n ω t (cutTest M (r t) (F.base i)) := by
  rw [rawSourceTests_value,fullSourceList,finSumFinEquiv_symm_apply_natAdd]
  exact A.scaled_cut (evidenceTests M F) n ω t i

theorem rawSourceTests_one (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) :
    A.physicalValue (rawSourceTests M F) n ω t (Fin.natAdd (m+1) F.oneIndex) =
      A.unitCutValue n ω t := by
  rw [rawSourceTests_cut,F.one_eq]
  rfl

/-- The input to G5.42 already belongs to the zero-initial subspace on
every stream, including when the horizon consists of just one point. -/
theorem rawSourceTests_polygon_one_zero (hH : 0 ≤ H) (n : ℕ) (ω : Noise M.toSamplerData n) :
    A.physicalPolygonPath (rawSourceTests M F) H n ω ⟨0,le_rfl,hH⟩
      (Fin.natAdd (m+1) F.oneIndex) = 0 := by
  change polygon H (n+2) (A.physicalValue (rawSourceTests M F) n ω) 0 _ = _
  by_cases h : H = 0
  · simp [polygon,h,rawSourceTests_one,A.unitCutValue_zero]
  · simp [polygon,h,Ne.symm h,rawSourceTests_one,A.unitCutValue_zero]

/-- Continuous approximation of all source slots on the same physical row. -/
def rawSourcePolygon (hH : 0 ≤ H) (n : ℕ) (ω : Noise M.toSamplerData n) :
    LimitPaths H (FullSourceSlot m l) :=
  recordCutLiveProjectionPath M (evidenceTests M F) hH (Fin.natAdd (m+1))
    (A.physicalPolygonPath (rawSourceTests M F) H n ω)

theorem measurable_rawSourcePolygon (hH : 0 ≤ H) (n : ℕ) :
    Measurable (rawSourcePolygon M F A hH n) :=
  (continuous_recordCutLiveProjectionPath M (evidenceTests M F) hH (Fin.natAdd (m+1))).measurable.comp
    (A.measurable_physicalPolygonPath (rawSourceTests M F) H n)

theorem rawSourcePolygon_live (hH : 0 ≤ H) (n : ℕ) (ω : Noise M.toSamplerData n)
    (t : ClockInterval H) (i : Fin l) :
    let w := A.physicalPolygonPath (rawSourceTests M F) H n ω
    rawSourcePolygon M F A hH n ω t (.inr i) =
      w t (Fin.natAdd (m+1) i) - liveTraceCoeff M (F.base i) t *
        w t (Fin.natAdd (m+1) F.oneIndex) :=
  liveProjectionPath_apply M (evidenceTests M F) hH (Fin.natAdd (m+1)) _
    (rawSourceTests_polygon_one_zero M F A hH n ω) t i

/-- The limiting source law is fixed by the same map for both algorithms. -/
theorem rawSourcePolygon_tendsto (hH : 0 ≤ H)
    {Q : ProbabilityMeasure (LimitPaths H (Fin ((m+1)+l)))}
    (h : A.RawPhysicalPathCLT κ (rawSourceTests M F) Q) :
    TendstoInDistribution (rawSourcePolygon M F A hH) atTop id (runLaw M.toSamplerData)
      (Q.map (recordCutLiveProjectionPath M (evidenceTests M F) hH (Fin.natAdd (m+1)))).toMeasure := by
  have hp : TendstoInDistribution (A.physicalPolygonPath (rawSourceTests M F) H)
      atTop id (runLaw M.toSamplerData) Q.toMeasure := by
    obtain ⟨W,V,hW,hV,_,_,hw⟩ := h.uniform
    apply hw.congr
    · intro n
      filter_upwards [hW n] with ω hω
      exact ContinuousMap.ext (hω ·)
    · filter_upwards [hV] with w hw
      ext s i
      simpa [pathValue,s.2] using congrFun (hw s) i
  have ht := hp.continuous_comp
    (continuous_recordCutLiveProjectionPath M (evidenceTests M F) hH (Fin.natAdd (m+1)))
  refine ⟨ht.forall_aemeasurable,measurable_id.aemeasurable,?_⟩
  have he (n : ℕ) : recordCutLiveProjectionPath M (evidenceTests M F) hH (Fin.natAdd (m+1)) ∘
      A.physicalPolygonPath (rawSourceTests M F) H n = rawSourcePolygon M F A hH n := rfl
  simpa only [he,Function.comp_id,ProbabilityMeasure.toMeasure_map,Measure.map_id] using ht.tendsto

end ParticleReview
