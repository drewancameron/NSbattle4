module

public import Challenge
import StoppingPath
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Independent estimation of the positive mass and conditional evidence

For a likelihood with structural zeros, the two estimators may live on
different probability spaces at each population size. Independence is
implemented by taking the product of their row laws. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview.RandomRank

variable {Ω : ℕ → Type*} {Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ξ n)]
  (μ : ∀ n, Measure (Ω n)) (ν : ∀ n, Measure (Ξ n))
  [∀ n, IsProbabilityMeasure (μ n)] [∀ n, IsProbabilityMeasure (ν n)]

private theorem independent_pair {X : ∀ n, Ω n → ℝ} {Y : ∀ n, Ξ n → ℝ}
    {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    (hx : TendstoInDistribution X atTop id μ P)
    (hy : TendstoInDistribution Y atTop id ν Q) :
    TendstoInDistribution (fun n p => (X n p.1, Y n p.2)) atTop id
      (fun n => (μ n).prod (ν n)) (P.prod Q) := by
  refine ⟨fun n => (((hX n).comp measurable_fst).prodMk
    ((hY n).comp measurable_snd)).aemeasurable, aemeasurable_id, ?_⟩
  have h := (ProbabilityMeasure.continuous_prod.tendsto _).comp
    (hx.tendsto.prodMk_nhds hy.tendsto)
  apply Tendsto.congr (f₁ := _) _ (by
    simpa only [Function.comp_def, ProbabilityMeasure.prod, ProbabilityMeasure.coe_mk,
      Measure.map_id] using h)
  intro n
  exact Subtype.ext (Measure.map_prod_map _ _ (hX n) (hY n))

private theorem independent_gaussian_sum {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) (z α : ℝ) :
    ((gaussianReal 0 v.toNNReal).prod (gaussianReal 0 w.toNNReal)).map
      (fun p => z * p.1 + α * p.2) = gaussianReal 0 (z ^ 2 * v + α ^ 2 * w).toNNReal := by
  let P := gaussianReal 0 v.toNNReal
  let Q := gaussianReal 0 w.toNNReal
  have h : (P.prod Q).map (fun p => z * p.1 + α * p.2) =
      (P.map (z * ·)) ∗ (Q.map (α * ·)) := by
    rw [Measure.conv, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [h]
  unfold P Q
  rw [gaussianReal_map_const_mul, gaussianReal_map_const_mul, gaussianReal_conv_gaussianReal,
    mul_zero, mul_zero, add_zero]
  congr 1
  rw [← NNReal.coe_inj]
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal v hv,
    Real.coe_toNNReal w hw, Real.coe_toNNReal _
      (add_nonneg (mul_nonneg (sq_nonneg z) hv) (mul_nonneg (sq_nonneg α) hw))]

/-- Multiply an independent positive-mass estimate by a conditional
evidence estimate. Both marginal limits use the same population scale.
For a prior pilot with sample size asymptotic to `c * population n`, the
Bernoulli variance input is `v = α * (1 - α) / c`. Either marginal limit
may be degenerate. -/
theorem supportProductCLT {A : ∀ n, Ω n → ℝ} {Y : ∀ n, Ξ n → ℝ} {α z v w : ℝ}
    (hA : ∀ n, Measurable (A n)) (hY : ∀ n, Measurable (Y n))
    (hv : 0 ≤ v) (hw : 0 ≤ w)
    (ha : TendstoInDistribution (fun n ω => Real.sqrt (population n) * (A n ω - α))
      atTop id μ (gaussianReal 0 v.toNNReal))
    (hy : TendstoInDistribution (fun n ω => Real.sqrt (population n) * (Y n ω - z))
      atTop id ν (gaussianReal 0 w.toNNReal)) :
    TendstoInDistribution (fun n p => Real.sqrt (population n) * (A n p.1 * Y n p.2 - α * z))
      atTop id (fun n => (μ n).prod (ν n)) (gaussianReal 0 (z ^ 2 * v + α ^ 2 * w).toNNReal) := by
  have hj := independent_pair μ ν (fun n => ((hA n).sub_const α).const_mul _)
    (fun n => ((hY n).sub_const z).const_mul _) ha hy
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
  have ht := (Real.tendsto_sqrt_atTop.comp hN).inv_tendsto_atTop
  have hc (ε : ℝ) (he : 0 < ε) :
      Tendsto (fun n => (μ n).prod (ν n) {_p | ε ≤ |(Real.sqrt (population n))⁻¹ - 0|})
        atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Metric.tendsto_nhds.mp ht ε he] with n hn
    rw [Real.dist_eq] at hn
    change |(Real.sqrt (population n))⁻¹ - 0| < ε at hn
    simp only [hn.not_ge, Set.ofPred_false, measure_empty]
  have h := continuous_comp_slutsky_rows
    (g := fun p : (ℝ × ℝ) × ℝ => z * p.1.1 + α * p.1.2 + p.2 * p.1.1 * p.1.2)
    (Y := fun n _ => (Real.sqrt (population n))⁻¹) (by fun_prop) hj
    (fun _ => measurable_const) hc
  have hh : TendstoInDistribution
      (fun n p => Real.sqrt (population n) * (A n p.1 * Y n p.2 - α * z)) atTop
      (fun p => z * p.1 + α * p.2) (fun n => (μ n).prod (ν n))
      ((gaussianReal 0 v.toNNReal).prod (gaussianReal 0 w.toNNReal)) := by
    refine h.congr (fun n => ae_of_all _ fun p => ?_) (ae_of_all _ fun p => ?_)
    · have hs : 0 < Real.sqrt (population n) := by unfold population; positivity
      dsimp only
      field_simp
      ring
    · simp
  refine ⟨hh.forall_aemeasurable, aemeasurable_id, ?_⟩
  simpa only [Measure.map_id, independent_gaussian_sum hv hw] using hh.tendsto

end ParticleReview.RandomRank
