module

public import LiveCompanion
public import LiveProjectionGaussian
public import SamplerRawPaths
public import PolygonProjectionTransfer

/-! # The joint path limits for fixed records, moving cuts and the live cloud (G5.42) -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace NestedSampling
variable {d m l a : ℕ} {H : ℝ}

/-- A common measurable original-row L² envelope for records, strict cuts and
all live leaves against the single continuous projection of the cut polygons. -/
theorem recordCutLive_raw_projection_error (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (i : Fin a → Fin m ⊕ Fin l) (idx : Fin l → Fin a) (hidx : ∀ j, i (idx j) = .inr j) :
    let Y n ω t j := fluctuation M F n ω t (recordCutLiveCoord i j)
    let P n (ω : Noise M.toSamplerData n) := ContinuousMap.pi (fun j => recordCutPolygonPath M F n H (i j) ω)
    let X n ω := recordCutLiveProjectionPath M F hH idx (P n ω)
    ∃ E : (n : ℕ) → Noise M.toSamplerData n → ℝ,
      (∀ n, Measurable (E n)) ∧ (∀ n, MemLp (E n) 2 (runLaw M.toSamplerData n)) ∧
      Tendsto (fun n => lpNorm (E n) 2 (runLaw M.toSamplerData n)) atTop (𝓝 0) ∧
      ∀ n ω (t : ClockInterval H), ‖Y n ω t - X n ω t‖ ≤ E n ω := by
  intro Y P X
  let μ := runLaw M.toSamplerData
  obtain ⟨A,ha,hai,hal,hb⟩ := liveProjection_raw_vector_error_of_companion M F hH i idx hidx
    (live_companion_of_model M F hH)
  let B (n : ℕ) (ω : Noise M.toSamplerData n) := pathSup H (fun t j =>
    fluctuation M F n ω t (recordCutCoord (i j)) - polygon H (n+2) (fluctuation M F n ω) t (recordCutCoord (i j)))
  obtain ⟨hmB,hiB,hBl⟩ := recordCut_pathSup_projected_polygon_error M F hH i
  have hi n : MemLp (A n + B n) 2 (μ n) := (hai n).add (hiB n)
  have ht : Tendsto (fun n => lpNorm (A n + B n) 2 (μ n)) atTop (𝓝 0) := by
    exact squeeze_zero (fun _ => lpNorm_nonneg) (fun n => lpNorm_add_le (hai n) (by norm_num))
      (by simpa using hal.add hBl)
  have hdom (n) (ω : Noise M.toSamplerData n) (t : ClockInterval H) :
      ‖Y n ω t - X n ω t‖ ≤ (A n + B n) ω := by
    have hA0 := (norm_nonneg _).trans (hb n ω t)
    have hB0 : 0 ≤ B n ω := Real.iSup_nonneg fun _ => norm_nonneg _
    apply (pi_norm_le_iff_of_nonneg (add_nonneg hA0 hB0)).mpr
    intro j
    cases j with
    | inl k =>
      apply le_trans _ (le_add_of_nonneg_left hA0)
      exact (norm_le_pi_norm ((fun k => fluctuation M F n ω t (recordCutCoord (i k))) - P n ω t) k).trans
        (le_ciSup (recordCut_projected_error_bddAbove M F H i n ω) t)
    | inr k =>
      apply le_trans _ (le_add_of_nonneg_right hB0)
      exact (norm_le_pi_norm ((fun j => fluctuation M F n ω t (.live j)) -
        liveProjectionPath M F hH idx (P n ω) t) k).trans (hb n ω t)
  exact ⟨fun n => A n + B n,fun n => (ha n).add (hmB n),hi,ht,hdom⟩

/-- Augment the chosen record/cut law by its continuous live projection. Both
limits use this very same source law, with every time in the closed horizon. -/
theorem recordCutLive_path_limits_of_polygon (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (i : Fin a → Fin m ⊕ Fin l) (idx : Fin l → Fin a) (hidx : ∀ j, i (idx j) = .inr j)
    (Q : ProbabilityMeasure (LimitPaths H (Fin a)))
    (hQ : TendstoInDistribution (fun n ω => ContinuousMap.pi (fun j =>
      recordCutPolygonPath M F n H (i j) ω)) atTop id (runLaw M.toSamplerData) Q.toMeasure) :
    let Y n ω t j := fluctuation M F n ω t (recordCutLiveCoord i j)
    let ν := Q.map (recordCutLiveProjectionPath M F hH idx)
    J1Weak H (runLaw M.toSamplerData) ν.toMeasure Y pathValue ∧
      UniformWeak H (runLaw M.toSamplerData) ν.toMeasure (fun n ω => polygon H (n+2) (Y n ω)) pathValue := by
  intro Y ν
  let μ := runLaw M.toSamplerData
  let g := recordCutLiveProjectionPath M F hH idx
  let P n (ω : Noise M.toSamplerData n) := ContinuousMap.pi (fun j => recordCutPolygonPath M F n H (i j) ω)
  let X n (ω : Noise M.toSamplerData n) := g (P n ω)
  have hg : Continuous g := continuous_recordCutLiveProjectionPath M F hH idx
  have hX : TendstoInDistribution X atTop g μ Q.toMeasure := hQ.continuous_comp hg
  have hν : TendstoInDistribution X atTop id μ ν.toMeasure := by
    refine ⟨hX.forall_aemeasurable,measurable_id.aemeasurable,?_⟩
    simpa only [ν,Measure.map_id,ProbabilityMeasure.toMeasure_map,g] using hX.tendsto
  have hm (n) : Measurable (P n) := ContinuousMap.measurable_iff_eval.mpr fun t =>
    Measurable.of_eval fun j => ContinuousMap.measurable_iff_eval.mp
      (measurable_recordCutPolygonPath M F n H (i j)) t
  have hmX n : Measurable (X n) := hg.measurable.comp (hm n)
  obtain ⟨E,hmE,hi,ht,hdom⟩ := recordCutLive_raw_projection_error M F hH i idx hidx
  constructor
  · let D n := (finiteJumpExpansion_fluctuation M F hH (recordCutLiveCoord i) n).path
    refine ⟨D,continuousDPath,fun _ => ae_of_all _ (fun _ _ => rfl),
      ae_of_all _ (fun w t => ?_),inferInstance,inferInstance,?_⟩
    · simp [continuousDPath,pathValue,t.2]
    · exact tendstoInDistribution_DPath_of_uniform_L2 hν
        (fun n => (finiteJumpExpansion_fluctuation M F hH (recordCutLiveCoord i) n).measurable_path hH)
        hi ht hdom
  · refine ⟨fun n ω => polygonPath (by omega : 0 < n+2) H (Y n ω),id,
      fun _ => ae_of_all _ (fun _ _ => rfl),ae_of_all _ (fun w t => ?_),
      inferInstance,inferInstance,?_⟩
    · simp [pathValue,t.2]
    · apply tendstoInDistribution_polygon_of_uniform_L2 hν hmX _ hmE
        hi ht hdom
      intro n t _ j
      cases j with
      | inl k => exact measurable_recordCutValue M F n t (i k)
      | inr k => exact (((measurable_liveMean _ n (completed n t) (F.continuous_base k).measurable).sub_const
          (fluidLiveMean M t (F.base k))).const_mul _)

/-- Gaussian projections and covariances on the particular image of the
specified record/cut limit law, so its other moments can be transferred too. -/
theorem recordCutLive_gaussian_image (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (i : Fin a → Fin m ⊕ Fin l) (idx : Fin l → Fin a) (hidx : ∀ j, i (idx j) = .inr j)
    (Q : ProbabilityMeasure (LimitPaths H (Fin a)))
    (hL : ∀ (p : ℕ) (t : Fin p → ClockInterval H) (j : Fin p → Fin a),
      (Q.map (pathEvaluation t j)).toMeasure = multivariateGaussian 0 (recordCutCovMatrix M F t (i ∘ j))) :
    let ν := Q.map (recordCutLiveProjectionPath M F hH idx)
    (∀ s t : ClockInterval H, ∀ u v, covEntry ν.toMeasure pathValue s u t v =
      limitCov M F s (recordCutLiveCoord i u) t (recordCutLiveCoord i v)) ∧
    ∀ (p : ℕ) (t : Fin p → ClockInterval H) (j : Fin p → Fin a ⊕ Fin l) (b : Fin p → ℝ),
      let q := ∑ u, ∑ v, b u * b v * limitCov M F (t u) (recordCutLiveCoord i (j u))
        (t v) (recordCutLiveCoord i (j v))
      0 ≤ q ∧ ν.toMeasure.map (fun w => ∑ u, b u * w (t u) (j u)) = gaussianReal 0 q.toNNReal := by
  let g := recordCutLiveProjectionPath M F hH idx
  have hg : Measurable g := (continuous_recordCutLiveProjectionPath M F hH idx).measurable
  dsimp only
  constructor
  · intro s t u v
    have hs : Measurable (fun w : LimitPaths H (Fin a ⊕ Fin l) => w s u) :=
      (measurable_pi_apply u).comp (ContinuousMap.measurable_eval s)
    have ht : Measurable (fun w : LimitPaths H (Fin a ⊕ Fin l) => w t v) :=
      (measurable_pi_apply v).comp (ContinuousMap.measurable_eval t)
    have hc := covEntry_of_liveProjection_evaluations M F hH i Q hL idx hidx s t u v
    simp only [covEntry,pathValue,dite_eq_left s.2,dite_eq_left t.2] at hc ⊢
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map (f := fun w : LimitPaths H (Fin a ⊕ Fin l) => w s u * w t v)
        hg.aemeasurable (hs.mul ht).aestronglyMeasurable,
      integral_map (f := fun w : LimitPaths H (Fin a ⊕ Fin l) => w s u) hg.aemeasurable hs.aestronglyMeasurable,
      integral_map (f := fun w : LimitPaths H (Fin a ⊕ Fin l) => w t v) hg.aemeasurable ht.aestronglyMeasurable]
    exact hc
  · intro p t j b
    have he : Measurable (fun w : LimitPaths H (Fin a ⊕ Fin l) => ∑ u, b u * w (t u) (j u)) :=
      Finset.measurable_sum _ fun u _ =>
        (((measurable_pi_apply (j u)).comp (ContinuousMap.measurable_eval (t u))).const_mul _)
    simp only [ProbabilityMeasure.toMeasure_map,Measure.map_map he (continuous_recordCutLiveProjectionPath M F hH idx).measurable]
    exact gaussian_linear_of_liveProjection_evaluations M F hH i Q hL idx hidx t j b

/-- One continuous centered Gaussian law for the original record/cut list and
all live leaves, for the actual raw vector and the polygon through its physical
observations. The selected source list contains the cut of each live leaf. -/
theorem recordCutLive_joint_path_clt (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (i : Fin a → Fin m ⊕ Fin l) (idx : Fin l → Fin a) (hidx : ∀ j, i (idx j) = .inr j) :
    let Y n ω t j := fluctuation M F n ω t (recordCutLiveCoord i j)
    ∃ ν : ProbabilityMeasure (LimitPaths H (Fin a ⊕ Fin l)),
      J1Weak H (runLaw M.toSamplerData) ν.toMeasure Y pathValue ∧
      UniformWeak H (runLaw M.toSamplerData) ν.toMeasure (fun n ω => polygon H (n+2) (Y n ω)) pathValue ∧
      (∀ s t : ClockInterval H, ∀ u v, covEntry ν.toMeasure pathValue s u t v =
        limitCov M F s (recordCutLiveCoord i u) t (recordCutLiveCoord i v)) ∧
      ∀ (p : ℕ) (t : Fin p → ClockInterval H) (j : Fin p → Fin a ⊕ Fin l) (b : Fin p → ℝ),
        let q := ∑ u, ∑ v, b u * b v * limitCov M F (t u) (recordCutLiveCoord i (j u))
          (t v) (recordCutLiveCoord i (j v))
        0 ≤ q ∧ ν.toMeasure.map (fun w => ∑ u, b u * w (t u) (j u)) = gaussianReal 0 q.toNNReal := by
  intro Y
  obtain ⟨Q,hQ,hL⟩ := recordCutPolygonPath_clt M F hH i
  let g := recordCutLiveProjectionPath M F hH idx
  have h := recordCutLive_path_limits_of_polygon M F hH i idx hidx Q hQ
  exact ⟨Q.map g,h.1,h.2,recordCutLive_gaussian_image M F hH i idx hidx Q hL⟩

end NestedSampling
