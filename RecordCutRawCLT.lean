module

public import RecordCutRawMeasurable
public import RecordCutPolygonCLT
public import RecordCutPolygonError
public import RecordCutSupBounds
public import J1UniformTransfer

/-! # Raw and polygonal record/cut CLT on one Gaussian path law (G5.32) -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace NestedSampling
variable {d m l a : ℕ} {H : ℝ}

/-- Transfer the physical polygon law to its actual raw vector while retaining
the specified continuous path law. -/
theorem recordCut_raw_j1Weak_of_polygon (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (i : Fin a → Fin m ⊕ Fin l) (Q : ProbabilityMeasure (LimitPaths H (Fin a)))
    (hQ : TendstoInDistribution (fun n ω => ContinuousMap.pi (fun j =>
      recordCutPolygonPath M F n H (i j) ω)) atTop id (runLaw M.toSamplerData) Q.toMeasure) :
    J1Weak H (runLaw M.toSamplerData) Q.toMeasure
      (fun n ω t j => fluctuation M F n ω t (recordCutCoord (i j))) pathValue := by
  obtain ⟨_,hE,he⟩ := recordCut_pathSup_projected_polygon_error M F hH i
  refine ⟨recordCutRawPath M F hH i,continuousDPath,fun _ => ae_of_all _ fun _ _ => rfl,
    ae_of_all _ (fun w t => by simp [continuousDPath,pathValue,t.2]),inferInstance,inferInstance,?_⟩
  exact tendstoInDistribution_DPath_of_uniform_L2 hQ (measurable_recordCutRawPath M F hH i)
    hE he fun n ω t => le_ciSup (recordCut_projected_error_bddAbove M F H i n ω) t

/-- For any finite mixed list, the actual raw vector in J₁ and its full
challenge polygon in the uniform topology converge to the same continuous
Gaussian law. Its covariances include all record/cut cross terms. -/
theorem recordCut_joint_path_clt (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (i : Fin a → Fin m ⊕ Fin l) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      J1Weak H (runLaw M.toSamplerData) Q.toMeasure
        (fun n ω t j => fluctuation M F n ω t (recordCutCoord (i j))) pathValue ∧
      UniformWeak H (runLaw M.toSamplerData) Q.toMeasure
        (fun n ω t j => polygon H (n+2) (fluctuation M F n ω) t (recordCutCoord (i j))) pathValue ∧
      (∀ s t : ClockInterval H, ∀ u v, covEntry Q.toMeasure pathValue s u t v =
        limitCov M F s (recordCutCoord (i u)) t (recordCutCoord (i v))) ∧
      ∀ (p : ℕ) (t : Fin p → ClockInterval H) (j : Fin p → Fin a) (b : Fin p → ℝ),
        let q := ∑ r, ∑ s, b r * b s *
          limitCov M F (t r) (recordCutCoord (i (j r))) (t s) (recordCutCoord (i (j s)))
        0 ≤ q ∧ Q.toMeasure.map (fun w => ∑ r, b r * w (t r) (j r)) =
          gaussianReal 0 q.toNNReal := by
  obtain ⟨Q,hQ,hL⟩ := recordCutPolygonPath_clt M F hH i
  refine ⟨Q,?_,?_,covEntry_of_recordCut_evaluations M F i Q hL,
    fun _ => gaussian_linear_of_recordCut_evaluations M F i Q hL⟩
  · exact recordCut_raw_j1Weak_of_polygon M F hH i Q hQ
  · refine ⟨fun n ω => ContinuousMap.pi (fun j => recordCutPolygonPath M F n H (i j) ω),
      id,fun _ => ae_of_all _ fun _ _ => rfl,ae_of_all _ fun w t => ?_,
      inferInstance,inferInstance,hQ⟩
    simp [pathValue,t.2]

end NestedSampling
