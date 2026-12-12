module

public import RecordCutPolygonTightness
public import JointRecordSourceFiniteCLT
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! # Uniform path convergence of the challenge record and cut polygons (G5.32) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace NestedSampling
variable {d m l a p : ℕ} {H : ℝ}

/-- The challenge matrix on a finite collection of record and cut evaluations. -/
def recordCutCovMatrix (M : Model d) (F : Tests M m l) (t : Fin p → ClockInterval H)
    (i : Fin p → Fin m ⊕ Fin l) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun j k => limitCov M F (t j) (recordCutCoord (i j)) (t k) (recordCutCoord (i k))

/-- Every such matrix is a genuine covariance, including repeated evaluations. -/
theorem recordCutCovMatrix_posSemidef (M : Model d) (F : Tests M m l)
    (t : Fin p → ClockInterval H) (i : Fin p → Fin m ⊕ Fin l) :
    (recordCutCovMatrix M F t i).PosSemidef := by
  obtain ⟨z,hz⟩ := M.minimum_zero
  have h j := physicalWordSpan_measurable_bound M
    (fun b => (F.continuous_base b).measurable) F.bounded_base
    (recordCutTest_mem_physicalWordSpan M F (t j).2.1 (i j))
  simp only [recordCutCovMatrix,limitCov_recordCut]
  exact xiCovMatrix_posSemidef M hz (fun b g _ _ => M.tau_eq_massAngularTrace hz b g)
    t (fun j => recordCutTest M F (t j) (i j)) (fun j => (h j).1) (fun j => (h j).2)

/-- Identification of a jointly tight vector of continuous approximations from
the mixed raw evaluation CLT and the fixed-time square errors on the same rows. -/
theorem recordCutPath_clt_of_approximation (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (i : Fin a → Fin m ⊕ Fin l)
    (X : ∀ n, Noise M.toSamplerData n → Fin a → C(ClockInterval H, ℝ))
    (hm : ∀ n j, Measurable fun ω => X n ω j)
    (ht : ∀ j, IsTightMeasureSet (range fun n =>
      (runLaw M.toSamplerData n).map (fun ω => X n ω j)))
    (he : ∀ (t : ClockInterval H) (j : Fin a),
      let E := fun n ω => X n ω j t - fluctuation M F n ω t (recordCutCoord (i j))
      (∀ n, MemLp (E n) 2 (runLaw M.toSamplerData n)) ∧
        Tendsto (fun n => lpNorm (E n) 2 (runLaw M.toSamplerData n)) atTop (𝓝 0)) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      TendstoInDistribution (fun n ω => ContinuousMap.pi (X n ω)) atTop id
        (runLaw M.toSamplerData) Q.toMeasure ∧
      ∀ (p : ℕ) (t : Fin p → ClockInterval H) (j : Fin p → Fin a),
        (Q.map (pathEvaluation t j)).toMeasure =
          multivariateGaussian 0 (recordCutCovMatrix M F t (i ∘ j)) := by
  let L (p : ℕ) (t : Fin p → ClockInterval H) (j : Fin p → Fin a) :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin p)) :=
    ⟨multivariateGaussian 0 (recordCutCovMatrix M F t (i ∘ j)), inferInstance⟩
  have hraw n (t : ClockInterval H) j := measurable_recordCutValue M F n t (i j)
  have hd (p : ℕ) (t : Fin p → ClockInterval H) (j : Fin p → Fin a) :
      TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun k => X n ω (j k) (t k)))
        atTop id (runLaw M.toSamplerData) (L p t j).toMeasure :=
    vector_clt_of_row_L2
      (x := fun n ω k => fluctuation M F n ω (t k) (recordCutCoord (i (j k))))
      (y := fun n ω k => X n ω (j k) (t k))
      (fluctuation_recordCut_vector_clt_of_model M F hH t (i ∘ j))
      (fun n k => hraw n (t k) (j k))
      (fun n k => ContinuousMap.measurable_iff_eval.mp (hm n (j k)) (t k))
      (fun k => he (t k) (j k))
  obtain ⟨Q,hQ,hL⟩ := exists_vectorPathLaw_of_coordinate_limits hH (runLaw M.toSamplerData)
    X hm ht L hd
  exact ⟨Q,hQ,fun p t j => congrArg Subtype.val (hL p t j)⟩

/-- Recover the challenge covariance directly under a limiting path law.
Two entries of a mixed evaluation vector suffice, even when the matrix is singular. -/
theorem covEntry_of_recordCut_evaluations (M : Model d) (F : Tests M m l)
    (i : Fin a → Fin m ⊕ Fin l) (Q : ProbabilityMeasure (LimitPaths H (Fin a)))
    (hQ : ∀ (p : ℕ) (t : Fin p → ClockInterval H) (j : Fin p → Fin a),
      (Q.map (pathEvaluation t j)).toMeasure =
        multivariateGaussian 0 (recordCutCovMatrix M F t (i ∘ j)))
    (s t : ClockInterval H) (u v : Fin a) :
    covEntry Q.toMeasure pathValue s u t v =
      limitCov M F s (recordCutCoord (i u)) t (recordCutCoord (i v)) := by
  let T : Fin 2 → ClockInterval H := ![s,t]
  let J : Fin 2 → Fin a := ![u,v]
  let E := EuclideanSpace ℝ (Fin 2)
  let S := recordCutCovMatrix M F T (i ∘ J)
  let μ := multivariateGaussian 0 S
  have h : Q.toMeasure.map (pathEvaluation T J) = μ := hQ 2 T J
  have hp (k : Fin 2) : MemLp (fun x : E => x k) 2 μ :=
    IsGaussian.memLp_dual μ (EuclideanSpace.proj k) 2 (by norm_num)
  have hc := (covariance_eq_sub (hp 0) (hp 1)).symm.trans
    (covariance_eval_multivariateGaussian (recordCutCovMatrix_posSemidef M F T (i ∘ J)) 0 1)
  have hm (k : Fin 2) : Measurable (fun x : E => x k) := (EuclideanSpace.proj k).continuous.measurable
  have he := (continuous_pathEvaluation T J).measurable.aemeasurable (μ := Q.toMeasure)
  rw [← h,integral_map he ((hm 0).mul (hm 1)).aestronglyMeasurable,
    integral_map he (hm 0).aestronglyMeasurable,integral_map he (hm 1).aestronglyMeasurable] at hc
  simp only [covEntry,pathValue,dite_eq_left s.2,dite_eq_left t.2]
  exact hc

/-- Scalar linear forms under the same path law, as in the second clause of
the challenge Gaussian path law. -/
theorem gaussian_linear_of_recordCut_evaluations (M : Model d) (F : Tests M m l)
    (i : Fin a → Fin m ⊕ Fin l) (Q : ProbabilityMeasure (LimitPaths H (Fin a)))
    (hQ : ∀ (p : ℕ) (t : Fin p → ClockInterval H) (j : Fin p → Fin a),
      (Q.map (pathEvaluation t j)).toMeasure =
        multivariateGaussian 0 (recordCutCovMatrix M F t (i ∘ j)))
    (t : Fin p → ClockInterval H) (j : Fin p → Fin a) (b : Fin p → ℝ) :
    let q := ∑ r, ∑ s, b r * b s *
      limitCov M F (t r) (recordCutCoord (i (j r))) (t s) (recordCutCoord (i (j s)))
    0 ≤ q ∧ Q.toMeasure.map (fun w => ∑ r, b r * w (t r) (j r)) =
      gaussianReal 0 q.toNNReal := by
  let S := recordCutCovMatrix M F t (i ∘ j)
  have hS := recordCutCovMatrix_posSemidef M F t (i ∘ j)
  let μ := multivariateGaussian 0 S
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin p)) := ∑ r, b r • EuclideanSpace.proj r
  have hL (x : EuclideanSpace ℝ (Fin p)) : L x = ∑ r, b r * x r := by
    simp [L, sum_apply, smul_eq_mul]
  have hmap : Q.toMeasure.map (fun w => ∑ r, b r * w (t r) (j r)) = μ.map L := by
    have h : Q.toMeasure.map (pathEvaluation t j) = μ := hQ p t j
    rw [← h,Measure.map_map L.continuous.measurable (continuous_pathEvaluation t j).measurable]
    exact congrArg (fun f => Q.toMeasure.map f) (funext fun w => (hL (pathEvaluation t j w)).symm)
  have hv : variance L μ = ∑ r, ∑ s, b r * b s * S r s := by
    have hlp (r : Fin p) : MemLp (fun x : EuclideanSpace ℝ (Fin p) => x r) 2 μ :=
      IsGaussian.memLp_dual μ (EuclideanSpace.proj r) 2 (by norm_num)
    rw [funext hL, variance_fun_sum (fun r => (hlp r).const_mul (b r))]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro s _
    rw [covariance_const_mul_left, covariance_const_mul_right,
      covariance_eval_multivariateGaussian hS, mul_assoc]
  refine ⟨(variance_nonneg L μ).trans_eq hv,?_⟩
  rw [hmap,IsGaussian.map_eq_gaussianReal,L.integral_comp_id_comm IsGaussian.integrable_id,hv]
  simp only [μ,integral_id_multivariateGaussian,map_zero]
  rfl

/-- G5.32 for the challenge polygons. A single continuous vector law identifies
every deterministic list of terminal evaluations. -/
theorem recordCutPolygonPath_clt (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (i : Fin a → Fin m ⊕ Fin l) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      TendstoInDistribution (fun n ω => ContinuousMap.pi (fun j =>
        recordCutPolygonPath M F n H (i j) ω)) atTop id (runLaw M.toSamplerData) Q.toMeasure ∧
      ∀ (p : ℕ) (t : Fin p → ClockInterval H) (j : Fin p → Fin a),
        (Q.map (pathEvaluation t j)).toMeasure =
          multivariateGaussian 0 (recordCutCovMatrix M F t (i ∘ j)) :=
  recordCutPath_clt_of_approximation M F hH i
    (fun n ω j => recordCutPolygonPath M F n H (i j) ω)
    (fun n j => measurable_recordCutPolygonPath M F n H (i j))
    (fun j => isTightMeasureSet_recordCutPolygonPath M F hH (i j))
    (fun t j => recordCutPolygon_eval_error_L2 M F hH t (i j))

/-- The challenge's uniform convergence and both Gaussian path law clauses
restricted to any finite record and moving-cut list. -/
theorem recordCutPolygon_uniformWeak (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (i : Fin a → Fin m ⊕ Fin l) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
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
  refine ⟨Q,?_,covEntry_of_recordCut_evaluations M F i Q hL,
    fun _ => gaussian_linear_of_recordCut_evaluations M F i Q hL⟩
  refine ⟨fun n ω => ContinuousMap.pi (fun j => recordCutPolygonPath M F n H (i j) ω),
    id,fun _ => ae_of_all _ fun _ _ => rfl,ae_of_all _ fun w t => ?_,
    inferInstance,inferInstance,hQ⟩
  simp [pathValue,t.2]

end NestedSampling
