module

public import ParticleAdaptiveCut
public import ParticleAdaptivePath
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! # Mixed evaluations of historical records and moving strict cuts

G5.32 freezes each terminal test at its own deterministic time before
applying G4.66–67. Tight continuous approximations on either physical row
then have a law identified by the same family of mixed Gaussian evaluations. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set NestedSampling
open scoped Topology
namespace ParticleReview
variable {d a p : ℕ} {H : ℝ} (M : Model d) (c C κ : ℝ)

/-- Use the oracle backward covariance, including the initial sample. -/
def recordCutCovMatrix (F : Fin a → RecordCutTest d) (t : Fin p → ClockInterval H)
    (i : Fin p → Fin a) : Matrix (Fin p) (Fin p) ℝ :=
  oracleXiCovMatrix M c C κ t (fun j => (F (i j)).test M (t j))

/-- A single law specifies every joint evaluation, allowing repetitions. -/
def RecordCutEvaluations (F : Fin a → RecordCutTest d)
    (Q : ProbabilityMeasure (LimitPaths H (Fin a))) : Prop :=
  ∀ (p : ℕ) (t : Fin p → ClockInterval H) (i : Fin p → Fin a),
    (Q.map (pathEvaluation t i)).toMeasure =
      multivariateGaussian 0 (recordCutCovMatrix M c C κ F t i)

variable {c C}

theorem recordCutCovMatrix_posSemidef (hc : 0 < c) (hcC : c ≤ C)
    (F : Fin a → RecordCutTest d) (hH : 0 ≤ H)
    (t : Fin p → ClockInterval H) (i : Fin p → Fin a) :
    (recordCutCovMatrix M c C κ F t i).PosSemidef :=
  oracleXiCovMatrix_posSemidef M κ hc hcC hH t (fun j => (F (i j)).test M (t j))
    (fun j => (F (i j)).test_measurable M (t j)) (fun j => (F (i j)).test_bounded M (t j))

namespace AdaptiveRule
variable {M} (S : AdaptiveRule M) (κ : ℝ) (hc : 0 < c) (hcC : c ≤ C)
    (hS : S = clippedRule M c C κ ∨ S = oracleRule M c C κ)
    (F : Fin a → RecordCutTest d) (hH : 0 ≤ H)
include hS hc hcC hH

/-- Joint finite-dimensional convergence on the rule's own cloud. -/
theorem recordCut_vector_clt (t : Fin p → ClockInterval H) (i : Fin p → Fin a) :
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun j =>
      S.recordCutValue F n ω (t j) (i j))) atTop id (runLaw M.toSamplerData)
      (multivariateGaussian 0 (recordCutCovMatrix M c C κ F t i)) :=
  S.centeredRecord_vector_clt_of_borel κ hc hcC hS hH t (fun j => (F (i j)).test M (t j))
    (fun j => (F (i j)).test_measurable M (t j)) (fun j => (F (i j)).test_bounded M (t j))

/-- Coordinate tightness and pointwise row L² approximation suffice for
joint identification in the uniform topology. -/
theorem recordCutPath_clt_of_approximation
    (X : ∀ n, Noise M.toSamplerData n → Fin a → C(ClockInterval H, ℝ))
    (hm : ∀ n j, Measurable fun ω => X n ω j)
    (ht : ∀ j, IsTightMeasureSet (range fun n =>
      (runLaw M.toSamplerData n).map (fun ω => X n ω j)))
    (he : ∀ (t : ClockInterval H) (j : Fin a),
      let E := fun n ω => X n ω j t - S.recordCutValue F n ω t j
      (∀ n, MemLp (E n) 2 (runLaw M.toSamplerData n)) ∧
        Tendsto (fun n => lpNorm (E n) 2 (runLaw M.toSamplerData n)) atTop (𝓝 0)) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      TendstoInDistribution (fun n ω => ContinuousMap.pi (X n ω)) atTop id
        (runLaw M.toSamplerData) Q.toMeasure ∧
      RecordCutEvaluations M c C κ F Q := by
  let L (p : ℕ) (t : Fin p → ClockInterval H) (j : Fin p → Fin a) :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin p)) :=
    ⟨multivariateGaussian 0 (recordCutCovMatrix M c C κ F t j), inferInstance⟩
  have hraw n (t : ClockInterval H) j := S.measurable_recordCutValue F n t j
  have hd (p : ℕ) (t : Fin p → ClockInterval H) (j : Fin p → Fin a) :
      TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun k => X n ω (j k) (t k)))
        atTop id (runLaw M.toSamplerData) (L p t j).toMeasure :=
    vector_clt_of_row_L2
      (x := fun n ω k => S.recordCutValue F n ω (t k) (j k))
      (y := fun n ω k => X n ω (j k) (t k))
      (S.recordCut_vector_clt κ hc hcC hS F hH t j)
      (fun n k => hraw n (t k) (j k))
      (fun n k => ContinuousMap.measurable_iff_eval.mp (hm n (j k)) (t k))
      (fun k => he (t k) (j k))
  obtain ⟨Q,hQ,hL⟩ := exists_vectorPathLaw_of_coordinate_limits hH (runLaw M.toSamplerData)
    X hm ht L hd
  exact ⟨Q,hQ,fun p t j => congrArg Subtype.val (hL p t j)⟩

end AdaptiveRule

variable (hc : 0 < c) (hcC : c ≤ C) (F : Fin a → RecordCutTest d) (hH : 0 ≤ H)
    (Q : ProbabilityMeasure (LimitPaths H (Fin a)))
    (hL : RecordCutEvaluations M c C κ F Q)
include hc hcC hH hL

/-- Recover the two-time covariance directly under the common path law. -/
theorem covEntry_of_recordCut_evaluations (s t : ClockInterval H) (u v : Fin a) :
    covEntry Q.toMeasure pathValue s u t v =
      oracleXiCov M c C κ s ((F u).test M s) t ((F v).test M t) := by
  let T : Fin 2 → ClockInterval H := ![s,t]
  let J : Fin 2 → Fin a := ![u,v]
  let E := EuclideanSpace ℝ (Fin 2)
  let K := recordCutCovMatrix M c C κ F T J
  let μ := multivariateGaussian 0 K
  have h : Q.toMeasure.map (pathEvaluation T J) = μ := hL 2 T J
  have hp (k : Fin 2) : MemLp (fun x : E => x k) 2 μ :=
    IsGaussian.memLp_dual μ (EuclideanSpace.proj k) 2 (by norm_num)
  have hcov := (covariance_eq_sub (hp 0) (hp 1)).symm.trans
    (covariance_eval_multivariateGaussian (recordCutCovMatrix_posSemidef M κ hc hcC F hH T J) 0 1)
  have hm (k : Fin 2) : Measurable (fun x : E => x k) := (EuclideanSpace.proj k).continuous.measurable
  have he := (continuous_pathEvaluation T J).measurable.aemeasurable (μ := Q.toMeasure)
  rw [← h,integral_map he ((hm 0).mul (hm 1)).aestronglyMeasurable,
    integral_map he (hm 0).aestronglyMeasurable,integral_map he (hm 1).aestronglyMeasurable] at hcov
  simp only [covEntry,pathValue,dite_eq_left s.2,dite_eq_left t.2]
  exact hcov

/-- Every finite linear contrast is centered Gaussian, including at zero variance. -/
theorem gaussian_linear_of_recordCut_evaluations (t : Fin p → ClockInterval H)
    (j : Fin p → Fin a) (b : Fin p → ℝ) :
    let q := ∑ r, ∑ s, b r * b s * recordCutCovMatrix M c C κ F t j r s
    0 ≤ q ∧ Q.toMeasure.map (fun w => ∑ r, b r * w (t r) (j r)) =
      gaussianReal 0 q.toNNReal := by
  let K := recordCutCovMatrix M c C κ F t j
  have hS := recordCutCovMatrix_posSemidef M κ hc hcC F hH t j
  let μ := multivariateGaussian 0 K
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin p)) := ∑ r, b r • EuclideanSpace.proj r
  have hlin (x : EuclideanSpace ℝ (Fin p)) : L x = ∑ r, b r * x r := by
    simp [L, sum_apply, smul_eq_mul]
  have hmap : Q.toMeasure.map (fun w => ∑ r, b r * w (t r) (j r)) = μ.map L := by
    have h : Q.toMeasure.map (pathEvaluation t j) = μ := hL p t j
    rw [← h,Measure.map_map L.continuous.measurable (continuous_pathEvaluation t j).measurable]
    exact congrArg (fun f => Q.toMeasure.map f) (funext fun w => (hlin (pathEvaluation t j w)).symm)
  have hv : variance L μ = ∑ r, ∑ s, b r * b s * K r s := by
    have hlp (r : Fin p) : MemLp (fun x : EuclideanSpace ℝ (Fin p) => x r) 2 μ :=
      IsGaussian.memLp_dual μ (EuclideanSpace.proj r) 2 (by norm_num)
    rw [funext hlin, variance_fun_sum (fun r => (hlp r).const_mul (b r))]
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

/-- Every record or cut coordinate has zero mean on the closed clock interval. -/
theorem integral_pathValue_recordCut_eq_zero (t : ClockInterval H) (j : Fin a) :
    (∫ w, pathValue w t j ∂Q.toMeasure) = 0 := by
  have h := (gaussian_linear_of_recordCut_evaluations M κ hc hcC F hH Q hL
    (fun _ : Fin 1 => t) (fun _ => j) (fun _ => 1)).2
  simp only [Fin.sum_univ_one,one_mul] at h
  have hm : Measurable (fun w : LimitPaths H (Fin a) => w t j) :=
    (show Continuous (fun w : LimitPaths H (Fin a) => w t j) from
      (continuous_apply j).comp (continuous_eval_const t)).measurable
  simp only [pathValue,dite_eq_left t.2]
  have he := integral_id_gaussianReal (μ := 0)
    (v := (recordCutCovMatrix M c C κ F (fun _ : Fin 1 => t) (fun _ => j) 0 0).toNNReal)
  rw [← h, integral_map hm.aemeasurable (show Measurable (fun x : ℝ => x) from measurable_id).aestronglyMeasurable] at he
  exact he

end ParticleReview
