module

public import RefreshRecordCutSup
public import RecordCutPathMoments
import all FullObservationMoments
import all ObservationScale

/-! # Joint scheduled record and moving-cut moments (G5.65–69)

Use uniform comparison with the polygon on the physical row only.
Moments under the limit law follow by truncation and the higher row moments.
Convergence along arbitrary moving deterministic tuples yields uniform means
and covariances on the closed clock interval, including its two endpoints.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace NestedSampling.RefreshSchedule
variable {d m l a : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ}

/-- Centering under a concrete common path law follows from its one-dimensional
Gaussian projections, including projections of variance zero. -/
theorem integral_pathValue_recordCut_eq_zero (hrev : S.Reversible)
    (F : RefreshTests M S.moves m l) (hH : 0 ≤ H)
    (i : Fin a → Fin m ⊕ Fin l) (Q : ProbabilityMeasure (LimitPaths H (Fin a)))
    (hL : ∀ (p : ℕ) (t : Fin p → ClockInterval H) (j : Fin p → Fin a),
      (Q.map (pathEvaluation t j)).toMeasure =
        multivariateGaussian 0 (S.recordCutCovMatrix F t (i ∘ j)))
    (t : ClockInterval H) (j : Fin a) : (∫ w, pathValue w t j ∂Q.toMeasure) = 0 := by
  have h := (S.gaussian_linear_of_recordCut_evaluations hrev F hH i Q hL
    (fun _ : Fin 1 => t) (fun _ => j) (fun _ => 1)).2
  simp only [Fin.sum_univ_one,one_mul] at h
  have hm : Measurable (fun w : LimitPaths H (Fin a) => w t j) :=
    (show Continuous (fun w : LimitPaths H (Fin a) => w t j) from
      (continuous_apply j).comp (continuous_eval_const t)).measurable
  simp only [pathValue,dite_eq_left t.2]
  have he := integral_id_gaussianReal (μ := 0)
    (v := (refreshLimitCov M S.moves F t (recordCutCoord (i j)) t (recordCutCoord (i j))).toNNReal)
  rw [← h, integral_map hm.aemeasurable (show Measurable (fun x : ℝ => x) from measurable_id).aestronglyMeasurable] at he
  exact he

set_option maxHeartbeats 600000 in
/-- All evaluation moment clauses for both actual projected paths under
the same witness returned by recordCutPolygonPath_clt. -/
theorem recordCut_evaluationMoments (hrev : S.Reversible)
    (F : RefreshTests M S.moves m l) (hH : 0 ≤ H)
    (i : Fin a → Fin m ⊕ Fin l) (Q : ProbabilityMeasure (LimitPaths H (Fin a)))
    (hQ : TendstoInDistribution (fun n ω => ContinuousMap.pi (fun j =>
      S.recordCutPolygonPath F n H (i j) ω)) atTop id (runLaw M.toSamplerData) Q.toMeasure)
    (hL : ∀ (p : ℕ) (t : Fin p → ClockInterval H) (j : Fin p → Fin a),
      (Q.map (pathEvaluation t j)).toMeasure =
        multivariateGaussian 0 (S.recordCutCovMatrix F t (i ∘ j))) :
    let W := fun n (ω : Noise M.toSamplerData n) s j => S.fluctuation F n ω s (recordCutCoord (i j))
    let V := fun n (ω : Noise M.toSamplerData n) s j =>
      polygon H (n+2) (S.fluctuation F n ω) s (recordCutCoord (i j))
    let K := fun s u t v => refreshLimitCov M S.moves F s (recordCutCoord (i u)) t (recordCutCoord (i v))
    EvaluationMoments H (runLaw M.toSamplerData) W Q K ∧
      EvaluationMoments H (runLaw M.toSamplerData) V Q K := by
  intro W V K
  have hfin j := (S.recordCut_pathSup_moments hrev F hH i Q hQ j).1
  have hz := S.integral_pathValue_recordCut_eq_zero hrev F hH i Q hL
  have hc := S.covEntry_of_recordCut_evaluations hrev F hH i Q hL
  let X (n) (ω : Noise M.toSamplerData n) := ContinuousMap.pi
    (fun j => S.recordCutPolygonPath F n H (i j) ω)
  have hX n : Measurable (X n) := ContinuousMap.measurable_iff_eval.mpr fun t =>
    Measurable.of_eval fun j => ContinuousMap.measurable_iff_eval.mp
      (S.measurable_recordCutPolygonPath F n H (i j)) t
  have hW n (t : ClockInterval H) : Measurable (fun ω => W n ω t) :=
    Measurable.of_eval fun j => S.measurable_recordCutValue F n t (i j)
  have hb n (ω : Noise M.toSamplerData n) :
      BddAbove (range fun s : ClockInterval H => ‖V n ω s‖) :=
    ⟨‖X n ω‖,forall_mem_range.mpr fun s => (X n ω).norm_coe_le_norm s⟩
  have hr := S.recordCut_pathSup_integral_pow hrev F hH i
  let E n ω := pathSup H (fun t j => W n ω t j - V n ω t j)
  obtain ⟨hm,hi,ht⟩ := S.recordCut_pathSup_projected_polygon_error hrev F hH i
  have hclose (n ω) (t : ClockInterval H) : ‖W n ω t - X n ω t‖ ≤ E n ω :=
    le_ciSup (S.recordCut_projected_error_bddAbove F H i n ω) t
  have hself (n ω) (t : ClockInterval H) : ‖V n ω t - X n ω t‖ ≤ 0 := by
    change ‖X n ω t - X n ω t‖ ≤ 0
    simp
  exact ⟨evaluationMoments_of_moving_product_clt (W := W) (P := runLaw M.toSamplerData)
      (K := K) (Q := Q) (S.recordCut_raw_bddAbove F H i)
      (fun j => ⟨_,fun n => ((hr j).choose_spec n).1⟩) hfin
      (fun _ => moving_product_of_uniform_approximation hH _ Q W X hW hQ hX E hm hi ht hclose) hz hc,
    evaluationMoments_of_moving_product_clt (W := V) (P := runLaw M.toSamplerData)
      (K := K) (Q := Q) hb (fun j => ⟨_,fun n => ((hr j).choose_spec n).2⟩) hfin
      (fun _ => moving_product_of_uniform_approximation hH _ Q V X
        (fun n t => ContinuousMap.measurable_iff_eval.mp (hX n) t) hQ hX
        (fun _ _ => 0) (fun _ => measurable_const) (fun _ => memLp_const (0:ℝ))
        (by simp) hself) hz hc⟩

/-- Original observation scales for a deterministic coordinate selection. -/
structure ProjectedObservationMoments (F : RefreshTests M S.moves m l) (H : ℝ)
    (c : Fin a → Coord m l) : Prop where
  bias : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ClockInterval H, ∀ i,
    Real.sqrt (population n) *
      |(∫ ω, S.observation F n ω t (c i) ∂runLaw M.toSamplerData n) - S.centre F t (c i)| < ε
  covariance : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s t : ClockInterval H, ∀ i j,
    |population n * covEntry (runLaw M.toSamplerData n) (S.observation F n) s (c i) t (c j) -
      refreshLimitCov M S.moves F s (c i) t (c j)| < ε

/-- G5.69 for a finite selection. The mixed products give the required
square integrability without imposing any additional row hypotheses. -/
theorem projectedObservationMoments_of_evaluations (F : RefreshTests M S.moves m l)
    (c : Fin a → Coord m l) (Q : ProbabilityMeasure (LimitPaths H (Fin a)))
    (h : EvaluationMoments H (runLaw M.toSamplerData)
      (fun n ω t i => S.fluctuation F n ω t (c i)) Q
      (fun s i t j => refreshLimitCov M S.moves F s (c i) t (c j))) :
    S.ProjectedObservationMoments F H c := by
  have hY (n : ℕ) (t : ClockInterval H) (i : Fin a) :
      MemLp (fun ω => S.fluctuation F n ω t (c i)) 2 (runLaw M.toSamplerData n) := by
    have h1 : Integrable (fun ω => S.fluctuation F n ω t (c i)) (runLaw M.toSamplerData n) := by
      simpa [coordinateProduct] using (h.mixed 1 (fun _ => t) (fun _ => i)).1 n
    apply (memLp_two_iff_integrable_sq h1.aestronglyMeasurable).mpr
    simpa [coordinateProduct] using (h.mixed 2 (fun _ => t) (fun _ => i)).1 n
  have hX (n : ℕ) (t : ClockInterval H) (i : Fin a) :
      MemLp (fun ω => S.observation F n ω t (c i)) 2 (runLaw M.toSamplerData n) := by
    have hN : 0 < population n := by unfold population; positivity
    convert ((hY n t i).const_mul (Real.sqrt (population n))⁻¹).add
      (memLp_const (S.centre F t (c i))) using 1
    funext ω
    simp [Pi.add_apply, fluctuation, (Real.sqrt_pos.mpr hN).ne']
  constructor
  · intro ε hε
    filter_upwards [h.uniformMean ε hε] with n hn t i
    have hx := (hX n t i).integrable (by norm_num)
    simpa only [fluctuation, integral_const_mul, integral_sub hx (integrable_const _),
      integral_const, probReal_univ, one_smul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] using hn t i
  · intro ε hε
    filter_upwards [h.uniformCov ε hε] with n hn s t i j
    have hs := hX n s i
    have ht := hX n t j
    have hN : 0 ≤ population n := by unfold population; positivity
    have hcov : |covEntry (runLaw M.toSamplerData n) (S.fluctuation F n) s (c i) t (c j) -
        refreshLimitCov M S.moves F s (c i) t (c j)| < ε := hn s t i j
    rw [covEntry_eq_covariance _ _ _ _ _ _ (hY n s i) (hY n t j)] at hcov
    simp only [fluctuation, covariance_const_mul_left, covariance_const_mul_right,
      covariance_sub_const_left (hs.integrable (by norm_num)),
      covariance_sub_const_right (ht.integrable (by norm_num)), ← mul_assoc, Real.mul_self_sqrt hN] at hcov
    rwa [covEntry_eq_covariance _ _ _ _ _ _ hs ht]

/-- Both topologies, both moment families and every finite Gaussian
projection on a single path law for the selected coordinates. -/
structure ProjectedPathCLT (F : RefreshTests M S.moves m l) (H : ℝ)
    (c : Fin a → Coord m l) (Q : ProbabilityMeasure (LimitPaths H (Fin a))) : Prop where
  raw : J1Weak H (runLaw M.toSamplerData) Q.toMeasure
    (fun n ω t j => S.fluctuation F n ω t (c j)) pathValue
  uniform : UniformWeak H (runLaw M.toSamplerData) Q.toMeasure
    (fun n ω t j => polygon H (n+2) (S.fluctuation F n ω) t (c j)) pathValue
  covariance : ∀ s t : ClockInterval H, ∀ i j, covEntry Q.toMeasure pathValue s i t j =
    refreshLimitCov M S.moves F s (c i) t (c j)
  gaussian : ∀ (k : ℕ) (t : Fin k → ClockInterval H) (j : Fin k → Fin a) (b : Fin k → ℝ),
    let q := ∑ r, ∑ s, b r * b s * refreshLimitCov M S.moves F (t r) (c (j r)) (t s) (c (j s))
    0 ≤ q ∧ Q.toMeasure.map (fun w => ∑ r, b r * w (t r) (j r)) = gaussianReal 0 q.toNNReal
  rawMoments : ProjectedPathMoments H (runLaw M.toSamplerData)
    (fun n ω t j => S.fluctuation F n ω t (c j)) Q (fun s i t j => refreshLimitCov M S.moves F s (c i) t (c j))
  polygonMoments : ProjectedPathMoments H (runLaw M.toSamplerData)
    (fun n ω t j => polygon H (n+2) (S.fluctuation F n ω) t (c j)) Q
    (fun s i t j => refreshLimitCov M S.moves F s (c i) t (c j))
  observations : S.ProjectedObservationMoments F H c

/-- G5.32 and G5.65–69 on every finite record and moving-cut list.
The polygon is the projection of the challenge polygon, including its
final observation even when NH is nonintegral. -/
theorem recordCut_joint_path_clt_with_moments (hrev : S.Reversible)
    (F : RefreshTests M S.moves m l) (hH : 0 ≤ H)
    (i : Fin a → Fin m ⊕ Fin l) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      S.ProjectedPathCLT F H (recordCutCoord ∘ i) Q := by
  obtain ⟨Q, hQ, hL⟩ := S.recordCutPolygonPath_clt hrev F hH i
  obtain ⟨hr, hp⟩ := S.recordCut_evaluationMoments hrev F hH i Q hQ hL
  have hb := S.recordCut_pathSup_integral_pow hrev F hH i
  have hs := S.recordCut_pathSup_moments hrev F hH i Q hQ
  refine ⟨Q, S.recordCut_raw_j1Weak_of_polygon hrev F hH i Q hQ, ?_,
    S.covEntry_of_recordCut_evaluations hrev F hH i Q hL,
    fun _ => S.gaussian_linear_of_recordCut_evaluations hrev F hH i Q hL,
    ⟨hr, fun n j => ((hb j).choose_spec n).1.1, fun j => (hs j).1,
      fun k _ => ⟨_, fun n => ((hb (2*k)).choose_spec n).1.2⟩, fun j _ => (hs j).2.1⟩,
    ⟨hp, fun n j => ((hb j).choose_spec n).2.1, fun j => (hs j).1,
      fun k _ => ⟨_, fun n => ((hb (2*k)).choose_spec n).2.2⟩, fun j _ => (hs j).2.2⟩,
    S.projectedObservationMoments_of_evaluations F (recordCutCoord ∘ i) Q hr⟩
  refine ⟨fun n ω => ContinuousMap.pi (fun j => S.recordCutPolygonPath F n H (i j) ω),
    id, fun _ => ae_of_all _ fun _ _ => rfl, ae_of_all _ fun w t => ?_,
    inferInstance, inferInstance, hQ⟩
  simp [pathValue, t.2]

end NestedSampling.RefreshSchedule
