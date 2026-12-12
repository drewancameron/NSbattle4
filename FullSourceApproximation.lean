module

public import FullObservationProjection
public import RecordCutLivePathCLT
public import RecordCutSupMoments

/-! # The physical source law for the full G5 observation vector -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped Topology
namespace NestedSampling
variable {d m l : ℕ} {H : ℝ}

def fullSourcePolygon (M : Model d) (F : Tests M m l) (hH : 0 ≤ H) (n : ℕ)
    (ω : Noise M.toSamplerData n) : LimitPaths H (FullSourceSlot m l) :=
  recordCutLiveProjectionPath M (evidenceTests M F) hH (Fin.natAdd (m+1))
    (ContinuousMap.pi fun k => recordCutPolygonPath M (evidenceTests M F) n H (fullSourceList m l k) ω)

theorem measurable_fullSourcePolygon (M : Model d) (F : Tests M m l) (hH : 0 ≤ H) (n : ℕ) :
    Measurable (fullSourcePolygon M F hH n) := by
  apply (continuous_recordCutLiveProjectionPath M (evidenceTests M F) hH (Fin.natAdd (m+1))).measurable.comp
  exact ContinuousMap.measurable_iff_eval.mpr fun t => Measurable.of_eval fun j =>
    ContinuousMap.measurable_iff_eval.mp (measurable_recordCutPolygonPath M (evidenceTests M F) n H
      (fullSourceList m l j)) t

structure FullSourceLaw (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (Q : ProbabilityMeasure (LimitPaths H (FullSourceSlot m l))) : Prop where
  converges : TendstoInDistribution (fullSourcePolygon M F hH) atTop id (runLaw M.toSamplerData) Q.toMeasure
  squareIntegrable : MemLp id 2 Q.toMeasure
  covariance : ∀ s t : ClockInterval H, ∀ u v, covEntry Q.toMeasure pathValue s u t v =
    limitCov M (evidenceTests M F) s (fullSourceCoord m l u) t (fullSourceCoord m l v)
  gaussian : ∀ (p : ℕ) (t : Fin p → ClockInterval H) (j : Fin p → FullSourceSlot m l) (b : Fin p → ℝ),
    let q := ∑ u, ∑ v, b u * b v * limitCov M (evidenceTests M F) (t u) (fullSourceCoord m l (j u))
      (t v) (fullSourceCoord m l (j v))
    0 ≤ q ∧ Q.toMeasure.map (fun w => ∑ u, b u * w (t u) (j u)) = gaussianReal 0 q.toNNReal

private def augmentedLiveLinearMap (M : Model d) (F : Tests M m l) (hH : 0 ≤ H) :
    LimitPaths H (Fin ((m+1)+l)) →L[ℝ] LimitPaths H (FullSourceSlot m l) where
  toFun := recordCutLiveProjectionPath M (evidenceTests M F) hH (Fin.natAdd (m+1))
  map_add' x y := by
    ext t j
    cases j with
    | inl j => rfl
    | inr j =>
      change (x t _ + y t _) - _ * ((x t _ + y t _) - (x _ _ + y _ _)) =
        (x t _ - _ * (x t _ - x _ _)) + (y t _ - _ * (y t _ - y _ _))
      ring
  map_smul' a x := by
    ext t j
    cases j with
    | inl j => rfl
    | inr j =>
      change a * x t _ - _ * (a * x t _ - a * x _ _) = a * (x t _ - _ * (x t _ - x _ _))
      ring
  cont := continuous_recordCutLiveProjectionPath M (evidenceTests M F) hH (Fin.natAdd (m+1))

/-- The entire source tuple has one law, with the fixed likelihood record
included in all cross-covariances and Gaussian evaluations. -/
theorem exists_fullSourceLaw (M : Model d) (F : Tests M m l) (hH : 0 ≤ H) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (FullSourceSlot m l)), FullSourceLaw M F hH Q := by
  let G := evidenceTests M F
  let i := fullSourceList m l
  let idx : Fin l → Fin ((m+1)+l) := Fin.natAdd (m+1)
  have hidx (j : Fin l) : i (idx j) = .inr j := finSumFinEquiv_symm_apply_natAdd j
  obtain ⟨Q,hQ,hL⟩ := recordCutPolygonPath_clt M G hH i
  let g := augmentedLiveLinearMap M F hH
  obtain ⟨hc,hg⟩ := recordCutLive_gaussian_image M G hH i idx hidx Q hL
  refine ⟨Q.map g,⟨?_,?_,hc,hg⟩⟩
  · have hx := hQ.continuous_comp g.continuous
    refine ⟨hx.forall_aemeasurable,measurable_id.aemeasurable,?_⟩
    have he n : (g ∘ (fun ω => ContinuousMap.pi fun j => recordCutPolygonPath M G n H (i j) ω)) =
        fullSourcePolygon M F hH n := rfl
    simpa only [he,Function.comp_id,ProbabilityMeasure.toMeasure_map,Measure.map_id] using hx.tendsto
  · have he (w : LimitPaths H (Fin ((m+1)+l))) : pathSup H (pathValue w) = ‖w‖ := by
      rw [ContinuousMap.norm_eq_iSup_norm,pathSup]
      exact iSup_congr fun t => by simp [pathValue,t.2]
    have hmem : MemLp id 2 Q.toMeasure := by
      apply (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mpr
      simpa only [he,id_eq] using (recordCut_pathSup_moments M G hH i Q hQ 2).1
    rw [ProbabilityMeasure.toMeasure_map]
    apply (memLp_map_measure_iff measurable_id.aestronglyMeasurable g.continuous.measurable.aemeasurable).mpr
    exact hmem.continuousLinearMap_comp g

/-- Uniform row comparison of every source coordinate against the projected
cut polygons, with one common envelope. -/
theorem fullSourcePolygon_raw_error (M : Model d) (F : Tests M m l) (hH : 0 ≤ H) :
    ∃ E : (n : ℕ) → Noise M.toSamplerData n → ℝ,
      (∀ n, Measurable (E n)) ∧ (∀ n, MemLp (E n) 2 (runLaw M.toSamplerData n)) ∧
      Tendsto (fun n => lpNorm (E n) 2 (runLaw M.toSamplerData n)) atTop (𝓝 0) ∧
      ∀ n ω (t : ClockInterval H), ‖(fun u => fluctuation M (evidenceTests M F) n ω t (fullSourceCoord m l u)) -
        fullSourcePolygon M F hH n ω t‖ ≤ E n ω :=
  recordCutLive_raw_projection_error M (evidenceTests M F) hH (fullSourceList m l) (Fin.natAdd (m+1))
    (fun j => finSumFinEquiv_symm_apply_natAdd j)

end NestedSampling
