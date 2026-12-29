module

public import ParticleAdaptiveCutBound
public import ParticleAdaptiveCutRaw
public import ParticleAdaptiveCutCLT
public import RecordCutPolygonError
public import AsymptoticPathTightness
public import J1UniformTransfer

/-! # G5.31–32 on the two adaptive rows

Approximate the entire vector on the physical row before identifying the
continuous limit. The polygon uses the original value at H even if the last
cell is short. Its uniform error controls every evaluation and the vector
Skorokhod distance with the identity time change. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set NestedSampling
open scoped Topology
namespace ParticleReview.AdaptiveRule
variable {d a : ℕ} {M : Model d} {H c C : ℝ}
variable (S : AdaptiveRule M) (κ : ℝ) (hc : 0 < c) (hcC : c ≤ C)
    (hS : S = clippedRule M c C κ ∨ S = oracleRule M c C κ) (F : Fin a → RecordCutTest d)

/-- The prescribed interpolation of the centred and scaled vector. -/
def recordCutPolygon (H : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) :=
  polygon H (n+2) (S.recordCutValue F n ω)

def recordCutPolygonPath (H : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    LimitPaths H (Fin a) :=
  polygonPath (by omega : 0 < n+2) H (S.recordCutValue F n ω)

theorem measurable_recordCutPolygonPath (H : ℝ) (n : ℕ) :
    Measurable (S.recordCutPolygonPath F H n) :=
  measurable_polygonPath (by omega : 0 < n+2) (S.recordCutValue F n)
    (fun t _ => S.measurable_recordCutValue F n t)

def recordCutPolygonCoord (H : ℝ) (n : ℕ) (i : Fin a)
    (ω : Noise M.toSamplerData n) : C(ClockInterval H, ℝ) :=
  ⟨fun t => S.recordCutPolygon F H n ω t i,
    (continuous_apply i).comp (S.recordCutPolygonPath F H n ω).continuous⟩

theorem measurable_recordCutPolygonCoord (H : ℝ) (n : ℕ) (i : Fin a) :
    Measurable (S.recordCutPolygonCoord F H n i) :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    (measurable_pi_apply i).comp (ContinuousMap.measurable_iff_eval.mp
      (S.measurable_recordCutPolygonPath F H n) t)

/-- Every evaluation error is bounded by the very same supremum. -/
theorem recordCut_error_le (hH : 0 ≤ H) (n : ℕ) (ω : Noise M.toSamplerData n)
    (t : ClockInterval H) :
    ‖S.recordCutValue F n ω t - S.recordCutPolygonPath F H n ω t‖ ≤
      pathSup H (S.recordCutValue F n ω - S.recordCutPolygon F H n ω) := by
  obtain ⟨B,hB⟩ := (S.finiteJumpExpansion_recordCut F hH n).bounded ω
  let P := S.recordCutPolygonPath F H n ω
  refine le_ciSup (f := fun s : ClockInterval H => ‖S.recordCutValue F n ω s - P s‖)
    ⟨B + ‖P‖,forall_mem_range.mpr fun s => (norm_sub_le _ _).trans ?_⟩ t
  exact add_le_add (hB (mem_range_self s)) (P.norm_coe_le_norm s)

include hc hcC hS

/-- G5.31. The supremum and the finite maximum both precede integration. -/
theorem recordCut_polygon_pathSup_error (hH : 0 ≤ H) :
    let E := fun n ω => pathSup H (S.recordCutValue F n ω - S.recordCutPolygon F H n ω)
    (∀ n, Measurable (E n)) ∧ (∀ n, MemLp (E n) 2 (runLaw M.toSamplerData n)) ∧
      Tendsto (fun n => lpNorm (E n) 2 (runLaw M.toSamplerData n)) atTop (𝓝 0) :=
  polygon_pathSup_error_of_timeModulus hH (runLaw M.toSamplerData) (S.recordCutValue F)
    (fun n t _ => S.measurable_recordCutValue F n t)
    (fun n ω t ht i => S.continuousWithinAt_recordCutValue F n ω i t ht.1)
    (fun n => S.recordCut_raw_bound F n H)
    (fun i _ => S.recordCut_raw_modulus_lpNorm κ hc hcC hS F hH i)

theorem isTightMeasureSet_recordCutPolygonCoord (hH : 0 ≤ H) (i : Fin a) :
    IsTightMeasureSet (range fun n => (runLaw M.toSamplerData n).map
      (S.recordCutPolygonCoord F H n i)) := by
  apply isTightMeasureSet_of_asymptotic_timeModulus_lpNorm hH _ _
    (fun n => S.measurable_recordCutPolygonCoord F H n i)
  · let z : ClockInterval H := ⟨0,le_rfl,hH⟩
    have hf := (F i).test_measurable M 0
    have bf := (F i).test_bounded M 0
    have he (n) (ω : Noise M.toSamplerData n) : S.recordCutPolygonCoord F H n i ω z =
        S.fixedRecordPath n hH hf bf ω z := by
      change polygon H (n+2) (S.recordCutValue F n ω) 0 i = S.recordCutValue F n ω 0 i
      by_cases h0 : H = 0
      · simp [polygon,h0]
      · simp [polygon,h0,Ne.symm h0]
    change IsTightMeasureSet (range fun n => (runLaw M.toSamplerData n).map
      (fun ω => S.recordCutPolygonCoord F H n i ω z))
    simp_rw [he]
    obtain ⟨E,hsel⟩ := S.movingCut_inputs κ hc hcC hS hH
    exact isTightMeasureSet_map_continuous_comp (X := fun n => S.fixedRecordPath n hH hf bf)
      (f := fun x : C(ClockInterval H, ℝ) => x z) _ (fun n => S.measurable_fixedRecordPath n hH hf bf)
      (S.isTightMeasureSet_fixedRecordPath _ E hsel hH hf bf) (continuous_eval_const z)
  · intro ε hε
    exact polygon_timeModulus_lpNorm_of_raw i (S.recordCutValue F)
      (fun n ω => ⟨_, (S.recordCut_raw_bound F n H i).choose_spec ω⟩)
      (fun n δ => (continuous_timeModulus δ).measurable.comp (S.measurable_recordCutPolygonCoord F H n i))
      (fun _ => S.recordCut_raw_modulus_lpNorm κ hc hcC hS F hH i) hε

/-- G5.32. Identify the tight polygon by all its mixed evaluations. -/
theorem recordCutPolygonPath_clt (hH : 0 ≤ H) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      TendstoInDistribution (S.recordCutPolygonPath F H) atTop id (runLaw M.toSamplerData)
        Q.toMeasure ∧ RecordCutEvaluations M c C κ F Q := by
  refine S.recordCutPath_clt_of_approximation κ hc hcC hS F hH
    (fun n ω i => S.recordCutPolygonCoord F H n i ω) (S.measurable_recordCutPolygonCoord F H)
    (S.isTightMeasureSet_recordCutPolygonCoord κ hc hcC hS F hH) ?_
  intro t i Y
  obtain ⟨_,hi,ht⟩ := S.recordCut_polygon_pathSup_error κ hc hcC hS F hH
  have hm (n) : Measurable (Y n) :=
    (ContinuousMap.measurable_iff_eval.mp (S.measurable_recordCutPolygonCoord F H n i) t).sub
      (S.measurable_recordCutValue F n t i)
  have hd (n ω) : ‖Y n ω‖ ≤ pathSup H (S.recordCutValue F n ω - S.recordCutPolygon F H n ω) := by
    change ‖S.recordCutPolygonPath F H n ω t i - S.recordCutValue F n ω t i‖ ≤ _
    rw [norm_sub_rev]
    exact (norm_le_pi_norm (S.recordCutValue F n ω t - S.recordCutPolygonPath F H n ω t) i).trans
      (S.recordCut_error_le F hH n ω t)
  exact ⟨fun n => (hi n).mono' (hm n).aestronglyMeasurable (ae_of_all _ (hd n)),
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => lpNorm_nonneg)
      (fun n => lpNorm_mono_real (hi n) (hd n))⟩

/-- The same witness works for the actual càdlàg vector in J₁. -/
theorem recordCut_raw_j1Weak_of_polygon (hH : 0 ≤ H)
    (Q : ProbabilityMeasure (LimitPaths H (Fin a)))
    (hQ : TendstoInDistribution (S.recordCutPolygonPath F H) atTop id (runLaw M.toSamplerData)
      Q.toMeasure) :
    J1Weak H (runLaw M.toSamplerData) Q.toMeasure (S.recordCutValue F) pathValue := by
  obtain ⟨_,hi,ht⟩ := S.recordCut_polygon_pathSup_error κ hc hcC hS F hH
  refine ⟨S.recordCutRawPath F hH,continuousDPath,fun _ => ae_of_all _ fun _ _ => rfl,
    ae_of_all _ (fun w t => by simp [continuousDPath,pathValue,t.2]),inferInstance,inferInstance,?_⟩
  exact tendstoInDistribution_DPath_of_uniform_L2 hQ (S.measurable_recordCutRawPath F hH)
    hi ht (S.recordCut_error_le F hH)

end ParticleReview.AdaptiveRule
