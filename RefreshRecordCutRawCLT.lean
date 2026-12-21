module

public import RefreshRecordCutRaw
public import RefreshPolygonCLT
public import J1UniformTransfer

/-! # G5.32 on scheduled rows

The uniform L² bound on the interpolation error transfers the polygon limit to
the raw vector in J₁ while preserving one common continuous Gaussian law.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
namespace NestedSampling.RefreshSchedule
variable {d m l a : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ} {ι : Type*} [Fintype ι]

theorem recordCut_raw_bddAbove (F : RefreshTests M S.moves m l) (H : ℝ)
    (i : ι → Fin m ⊕ Fin l) (n : ℕ) (ω : Noise M.toSamplerData n) :
    BddAbove (range fun t : ClockInterval H =>
      ‖fun j => S.fluctuation F n ω t (recordCutCoord (i j))‖) := by
  choose B hB using fun j => S.recordCut_raw_bound F n H (i j)
  have h0 : 0 ≤ ∑ j, |B j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨_,forall_mem_range.mpr fun t => (pi_norm_le_iff_of_nonneg h0).mpr fun j => ?_⟩
  exact ((hB j ω t).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun j => |B j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))

theorem recordCut_projected_error_bddAbove (F : RefreshTests M S.moves m l) (H : ℝ)
    (i : ι → Fin m ⊕ Fin l) (n : ℕ) (ω : Noise M.toSamplerData n) :
    BddAbove (range fun t : ClockInterval H =>
      ‖(fun j => S.fluctuation F n ω t (recordCutCoord (i j))) -
        (fun j => polygon H (n+2) (S.fluctuation F n ω) t (recordCutCoord (i j)))‖) := by
  let P := ContinuousMap.pi (fun j => S.recordCutPolygonPath F n H (i j) ω)
  obtain ⟨B,hB⟩ := S.recordCut_raw_bddAbove F H i n ω
  refine ⟨B + ‖P‖,forall_mem_range.mpr fun t => (norm_sub_le _ _).trans ?_⟩
  exact add_le_add (hB (mem_range_self t)) (P.norm_coe_le_norm t)

/-- Transfer the physical polygon law to its actual raw vector while retaining
the specified continuous path law. -/
theorem recordCut_raw_j1Weak_of_polygon (hrev : S.Reversible)
    (F : RefreshTests M S.moves m l) (hH : 0 ≤ H)
    (i : Fin a → Fin m ⊕ Fin l) (Q : ProbabilityMeasure (LimitPaths H (Fin a)))
    (hQ : TendstoInDistribution (fun n ω => ContinuousMap.pi (fun j =>
      S.recordCutPolygonPath F n H (i j) ω)) atTop id (runLaw M.toSamplerData) Q.toMeasure) :
    J1Weak H (runLaw M.toSamplerData) Q.toMeasure
      (fun n ω t j => S.fluctuation F n ω t (recordCutCoord (i j))) pathValue := by
  obtain ⟨_,hE,he⟩ := S.recordCut_pathSup_projected_polygon_error hrev F hH i
  refine ⟨S.recordCutRawPath F hH i,continuousDPath,fun _ => ae_of_all _ fun _ _ => rfl,
    ae_of_all _ (fun w t => by simp [continuousDPath,pathValue,t.2]),inferInstance,inferInstance,?_⟩
  exact tendstoInDistribution_DPath_of_uniform_L2 hQ (S.measurable_recordCutRawPath F hH i)
    hE he fun n ω t => le_ciSup (S.recordCut_projected_error_bddAbove F H i n ω) t

/-- For any finite mixed list, the actual raw vector in J₁ and its full
challenge polygon in the uniform topology converge to the same continuous
Gaussian law. Its covariances include all record/cut cross terms. -/
theorem recordCut_joint_path_clt (hrev : S.Reversible)
    (F : RefreshTests M S.moves m l) (hH : 0 ≤ H)
    (i : Fin a → Fin m ⊕ Fin l) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      J1Weak H (runLaw M.toSamplerData) Q.toMeasure
        (fun n ω t j => S.fluctuation F n ω t (recordCutCoord (i j))) pathValue ∧
      UniformWeak H (runLaw M.toSamplerData) Q.toMeasure
        (fun n ω t j => polygon H (n+2) (S.fluctuation F n ω) t (recordCutCoord (i j))) pathValue ∧
      (∀ s t : ClockInterval H, ∀ u v, covEntry Q.toMeasure pathValue s u t v =
        refreshLimitCov M S.moves F s (recordCutCoord (i u)) t (recordCutCoord (i v))) ∧
      ∀ (p : ℕ) (t : Fin p → ClockInterval H) (j : Fin p → Fin a) (b : Fin p → ℝ),
        let q := ∑ r, ∑ s, b r * b s *
          refreshLimitCov M S.moves F (t r) (recordCutCoord (i (j r))) (t s) (recordCutCoord (i (j s)))
        0 ≤ q ∧ Q.toMeasure.map (fun w => ∑ r, b r * w (t r) (j r)) =
          gaussianReal 0 q.toNNReal := by
  obtain ⟨Q,hQ,hL⟩ := S.recordCutPolygonPath_clt hrev F hH i
  refine ⟨Q,?_,?_,S.covEntry_of_recordCut_evaluations hrev F hH i Q hL,
    fun _ => S.gaussian_linear_of_recordCut_evaluations hrev F hH i Q hL⟩
  · exact S.recordCut_raw_j1Weak_of_polygon hrev F hH i Q hQ
  · refine ⟨fun n ω => ContinuousMap.pi (fun j => S.recordCutPolygonPath F n H (i j) ω),
      id,fun _ => ae_of_all _ fun _ _ => rfl,ae_of_all _ fun w t => ?_,
      inferInstance,inferInstance,hQ⟩
    simp [pathValue,t.2]

end NestedSampling.RefreshSchedule
