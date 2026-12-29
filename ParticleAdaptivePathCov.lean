module

public import ParticleAdaptivePath
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! # Mean and covariance under the common Gaussian record law

G4.66–68 determine the law of each finite linear combination of path values.
Positive semidefiniteness identifies the matrix parameter with the actual
covariance even for a repeated or degenerate pair of observations. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview
variable {d a p : ℕ} {c C H : ℝ} (M : Model d) (κ : ℝ)
    (hc : 0 < c) (hcC : c ≤ C) (hH : 0 ≤ H)
    (f : Fin a → Point d → ℝ) (hf : ∀ i, Measurable (f i))
    (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B)
    (Q : ProbabilityMeasure (LimitPaths H (Fin a)))
    (hL : ∀ (p : ℕ) (t : Fin p → ClockInterval H) (j : Fin p → Fin a),
      (Q.map (pathEvaluation t j)).toMeasure =
        multivariateGaussian 0 (oracleXiCovMatrix M c C κ t (f ∘ j)))
include hc hcC hH hf bf hL

/-- Recover the two-time covariance directly under the common path law. -/
theorem covEntry_of_record_evaluations (s t : ClockInterval H) (u v : Fin a) :
    covEntry Q.toMeasure pathValue s u t v =
      oracleXiCov M c C κ s (f u) t (f v) := by
  let T : Fin 2 → ClockInterval H := ![s,t]
  let J : Fin 2 → Fin a := ![u,v]
  let E := EuclideanSpace ℝ (Fin 2)
  let K := oracleXiCovMatrix M c C κ T (f ∘ J)
  let μ := multivariateGaussian 0 K
  have h : Q.toMeasure.map (pathEvaluation T J) = μ := hL 2 T J
  have hp (k : Fin 2) : MemLp (fun x : E => x k) 2 μ :=
    IsGaussian.memLp_dual μ (EuclideanSpace.proj k) 2 (by norm_num)
  have hcov := (covariance_eq_sub (hp 0) (hp 1)).symm.trans
    (covariance_eval_multivariateGaussian (oracleXiCovMatrix_posSemidef M κ hc hcC hH T
      (f ∘ J) (fun r => hf (J r)) (fun r => bf (J r))) 0 1)
  have hm (k : Fin 2) : Measurable (fun x : E => x k) := (EuclideanSpace.proj k).continuous.measurable
  have he := (continuous_pathEvaluation T J).measurable.aemeasurable (μ := Q.toMeasure)
  rw [← h,integral_map he ((hm 0).mul (hm 1)).aestronglyMeasurable,
    integral_map he (hm 0).aestronglyMeasurable,integral_map he (hm 1).aestronglyMeasurable] at hcov
  simp only [covEntry,pathValue,dite_eq_left s.2,dite_eq_left t.2]
  exact hcov

/-- Every finite linear contrast is centered Gaussian, including at zero variance. -/
theorem gaussian_linear_of_record_evaluations (t : Fin p → ClockInterval H)
    (j : Fin p → Fin a) (b : Fin p → ℝ) :
    let q := ∑ r, ∑ s, b r * b s * oracleXiCov M c C κ (t r) (f (j r)) (t s) (f (j s))
    0 ≤ q ∧ Q.toMeasure.map (fun w => ∑ r, b r * w (t r) (j r)) =
      gaussianReal 0 q.toNNReal := by
  let K := oracleXiCovMatrix M c C κ t (f ∘ j)
  have hS := oracleXiCovMatrix_posSemidef M κ hc hcC hH t (f ∘ j)
    (fun r => hf (j r)) (fun r => bf (j r))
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

/-- Every record coordinate has zero mean on the closed clock interval. -/
theorem integral_pathValue_record_eq_zero (t : ClockInterval H) (j : Fin a) :
    (∫ w, pathValue w t j ∂Q.toMeasure) = 0 := by
  have h := (gaussian_linear_of_record_evaluations M κ hc hcC hH f hf bf Q hL
    (fun _ : Fin 1 => t) (fun _ => j) (fun _ => 1)).2
  simp only [Fin.sum_univ_one,one_mul] at h
  have hm : Measurable (fun w : LimitPaths H (Fin a) => w t j) :=
    (show Continuous (fun w : LimitPaths H (Fin a) => w t j) from
      (continuous_apply j).comp (continuous_eval_const t)).measurable
  simp only [pathValue,dite_eq_left t.2]
  have he := integral_id_gaussianReal (μ := 0)
    (v := (oracleXiCov M c C κ t (f j) t (f j)).toNNReal)
  rw [← h, integral_map hm.aemeasurable (show Measurable (fun x : ℝ => x) from measurable_id).aestronglyMeasurable] at he
  exact he

end ParticleReview
