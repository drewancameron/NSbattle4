module

public import GaussianEvidenceCovariance
public import GaussianPathApproximation
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! # Gaussian laws for integrated path observations (G5.58–60) -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace NestedSampling

private theorem centeredGaussian_charFun (v : ℝ) (hv : 0 ≤ v) (u : ℝ) :
    charFun (gaussianReal 0 v.toNNReal) u = (Real.exp (-(u^2/2)*v) : ℂ) := by
  rw [charFun_gaussianReal, Complex.ofReal_exp, Real.coe_toNNReal _ hv]
  push_cast
  congr 1
  ring

/-- An almost sure pointwise limit of centered Gaussian observations with a common
square-integrable envelope has the centered Gaussian law at its actual variance. -/
private theorem centeredGaussian_of_dominated_limit {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {Y g : Ω → ℝ}
    (hX : ∀ n, Measurable (X n)) (hY : MemLp Y 2 μ) (hg : MemLp g 2 μ)
    (hd : ∀ n ω, ‖X n ω‖ ≤ g ω) (ht : ∀ ω, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω)))
    (hG : ∀ n, ∃ v : NNReal, μ.map (X n) = gaussianReal 0 v) :
    μ.map Y = gaussianReal 0 (variance Y μ).toNNReal := by
  have hX₂ n := hg.mono' (hX n).aestronglyMeasurable (ae_of_all μ (hd n))
  have hmean := tendsto_integral_of_dominated_convergence g
    (fun n => (hX n).aestronglyMeasurable) (hg.integrable (by norm_num))
    (fun n => ae_of_all μ (hd n)) (ae_of_all μ ht)
  have hsquare := tendsto_integral_of_dominated_convergence (fun ω => g ω ^ 2)
    (fun n => ((hX n).pow_const 2).aestronglyMeasurable) hg.integrable_sq
    (fun n => ae_of_all μ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (X n ω)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hd n ω) 2)
    (ae_of_all μ fun ω => (ht ω).pow 2)
  have hv : Tendsto (fun n => variance (X n) μ) atTop (𝓝 (variance Y μ)) := by
    simpa only [variance_eq_sub (hX₂ _),variance_eq_sub hY,Pi.pow_apply] using
      hsquare.sub (hmean.pow 2)
  have hn n : μ.map (X n) = gaussianReal 0 (variance (X n) μ).toNNReal := by
    obtain ⟨v,hv⟩ := hG n
    rw [← variance_id_map (hX n).aemeasurable,hv,variance_id_gaussianReal,Real.toNNReal_coe]
  have hdist := tendstoInDistribution_of_ae_tendsto (fun n => (hX n).aemeasurable)
    hY.aemeasurable (ae_of_all μ ht)
  apply Measure.ext_of_charFun
  funext u
  apply tendsto_nhds_unique (hdist.tendsto_charFun u)
  simp_rw [hn,centeredGaussian_charFun _ (variance_nonneg ..)]
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp
    (Real.continuous_exp.continuousAt.tendsto.comp (hv.const_mul _))

variable {H : ℝ} {ι : Type*} [Fintype ι]

/-- Finite centered Gaussian evaluation laws determine the law of every continuous
linear scalar observation, including time integrals. -/
theorem gaussian_path_linear_of_evaluations (Q : ProbabilityMeasure (LimitPaths H ι))
    (h₂ : MemLp id 2 Q.toMeasure)
    (hG : ∀ (k : ℕ) (t : Fin k → ClockInterval H) (c : Fin k → ι) (b : Fin k → ℝ),
      ∃ v : NNReal, Q.toMeasure.map (fun w => ∑ i, b i * w (t i) (c i)) = gaussianReal 0 v)
    (L : LimitPaths H ι →L[ℝ] ℝ) :
    Q.toMeasure.map L = gaussianReal 0 (variance L Q.toMeasure).toNNReal := by
  obtain ⟨k,t,c,b,ht,hd⟩ := exists_finite_path_evaluations L
  apply centeredGaussian_of_dominated_limit (X := fun n w => ∑ i, b n i * w (t n i) (c n i))
    (g := fun w => ‖L‖ * ‖w‖) _ (h₂.continuousLinearMap_comp L) (h₂.norm.const_mul _) hd ht
    (fun n => hG (k n) (t n) (c n) (b n))
  intro n
  exact Finset.measurable_sum _ fun i _ =>
    ((measurable_pi_apply (c n i)).comp (ContinuousMap.measurable_eval (t n i))).const_mul _


variable {d m l : ℕ}

/-- The full continuous observation law satisfies both challenge Gaussian clauses,
with the precise covariance quadratic form also for degenerate projections. -/
theorem gaussianPathLaw_fullObservationProjection (M : Model d) (F : Tests M m l)
    (hH : 0 ≤ H) (Q : ProbabilityMeasure (LimitPaths H (FullSourceSlot m l)))
    (hQ : ∀ s t : ClockInterval H, ∀ u v, covEntry Q.toMeasure pathValue s u t v =
      limitCov M (evidenceTests M F) s (fullSourceCoord m l u) t (fullSourceCoord m l v))
    (hGauss : ∀ (k : ℕ) (t : Fin k → ClockInterval H) (j : Fin k → FullSourceSlot m l)
      (b : Fin k → ℝ),
      let q := ∑ u, ∑ v, b u * b v * limitCov M (evidenceTests M F)
        (t u) (fullSourceCoord m l (j u)) (t v) (fullSourceCoord m l (j v))
      0 ≤ q ∧ Q.toMeasure.map (fun w => ∑ i, b i * w (t i) (j i)) = gaussianReal 0 q.toNNReal)
    (h₂ : MemLp id 2 Q.toMeasure) :
    GaussianPathLaw M F H (Q.map (fullObservationProjection M F hH)) := by
  let P := fullObservationProjection M F hH
  let ν := Q.map P
  have hc := covEntry_fullObservationProjection M F hH Q hQ h₂
  refine ⟨hc,?_⟩
  intro k t c b q
  let E (i : Fin k) := pathCoordinateCLM (t i) (c i)
  let L := ∑ i, b i • E i
  have he (w : LimitPaths H (Coord m l)) : L w = ∑ i, b i * w (t i) (c i) := by
    simp [L,E,pathCoordinateCLM]
  have hν : MemLp id 2 ν.toMeasure := by
    rw [show ν.toMeasure = Q.toMeasure.map P from rfl]
    exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable P.continuous.aemeasurable).mpr
      (h₂.continuousLinearMap_comp P)
  have hE (i : Fin k) : MemLp (fun w => E i w) 2 ν.toMeasure := hν.continuousLinearMap_comp (E i)
  have hcov (i j : Fin k) : covariance (E i) (E j) ν.toMeasure =
      limitCov M F (t i) (c i) (t j) (c j) :=
    (covariance_pathCoordinate_eq hν (t i) (t j) (c i) (c j)).trans (hc _ _ _ _)
  have hv : variance L ν.toMeasure = q := by
    rw [funext he]
    change variance (fun w => ∑ i, b i * E i w) ν.toMeasure = q
    rw [variance_fun_sum (fun i => (hE i).const_mul (b i))]
    simp only [covariance_const_mul_left,covariance_const_mul_right,hcov,mul_assoc,mul_left_comm,q]
  have hg := gaussian_path_linear_of_evaluations Q h₂
    (fun n u j a => ⟨_,(hGauss n u j a).2⟩) (L.comp P)
  have hmap : ν.toMeasure.map L = Q.toMeasure.map (L.comp P) :=
    Measure.map_map L.continuous.measurable P.continuous.measurable
  have hvar : variance (L.comp P) Q.toMeasure = variance L ν.toMeasure := by
    rw [← variance_id_map (L.comp P).continuous.aemeasurable,
      ← variance_id_map L.continuous.aemeasurable,hmap]
  rw [hvar,hv,← hmap,funext he] at hg
  exact ⟨hv ▸ variance_nonneg L ν.toMeasure,hg⟩

end NestedSampling
