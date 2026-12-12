module

public import InitialEmpiricalCLT
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! # Joint fluctuations of finitely many initial empirical means -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology RealInnerProductSpace

namespace NestedSampling
variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Prior covariance matrix for a finite family of tests. -/
def initialTestCov (D : SamplerData d) (f : ι → Point d → ℝ) : Matrix ι ι ℝ :=
  fun i j => covariance (f i) (f j) D.prior

omit [DecidableEq ι] in
theorem variance_initialTest_sum (D : SamplerData d) {f : ι → Point d → ℝ}
    (hf : ∀ i, MemLp (f i) 2 D.prior) (t : ι → ℝ) :
    variance (fun x => ∑ i, t i * f i x) D.prior = t ⬝ᵥ initialTestCov D f *ᵥ t := by
  rw [variance_fun_sum (fun i => (hf i).const_mul (t i))]
  simp only [dotProduct, mulVec, initialTestCov, covariance_const_mul_left,
    covariance_const_mul_right, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [DecidableEq ι] in
theorem initialTestCov_posSemidef (D : SamplerData d) {f : ι → Point d → ℝ}
    (hf : ∀ i, MemLp (f i) 2 D.prior) : (initialTestCov D f).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    exact covariance_comm (f j) (f i)
  · intro t
    simpa only [star_trivial, ← variance_initialTest_sum D hf] using
      (variance_nonneg (fun x => ∑ i, t i * f i x) D.prior)

/-- Coordinatewise centred initial empirical means at fluctuation scale. -/
def initialFluctuationVector (D : SamplerData d) (f : ι → Point d → ℝ)
    (n : ℕ) (ω : Noise D n) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => Real.sqrt (population n) *
    (liveMean D n ω 0 (f i) - ∫ x, f i x ∂D.prior)

omit [DecidableEq ι] in
private theorem inner_initialFluctuationVector (D : SamplerData d) {f : ι → Point d → ℝ}
    (hf : ∀ i, MemLp (f i) 2 D.prior) (t : EuclideanSpace ℝ ι) (n : ℕ) (ω : Noise D n) : ⟪initialFluctuationVector D f n ω, t⟫ =
      Real.sqrt (population n) * (liveMean D n ω 0 (fun x => ∑ i, t i * f i x) - ∫ x, ∑ i, t i * f i x ∂D.prior) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, initialFluctuationVector,
      liveMean]
    rw [integral_finsetSum _ fun i _ => ((hf i).integrable (by norm_num)).const_mul _]
    simp_rw [integral_const_mul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Label n))), Finset.sum_div,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum]
    ring

omit [DecidableEq ι] in
/-- Every scalar projection has prior variance given by the covariance matrix. -/
theorem initialFluctuationVector_projection_clt (D : SamplerData d) {f : ι → Point d → ℝ}
    (hm : ∀ i, Measurable (f i)) (hf : ∀ i, MemLp (f i) 2 D.prior)
    (t : EuclideanSpace ℝ ι) :
    TendstoInDistribution (fun n ω => ⟪initialFluctuationVector D f n ω, t⟫) atTop id
      (runLaw D) (gaussianReal 0 (t ⬝ᵥ initialTestCov D f *ᵥ t).toNNReal) := by
  simp_rw [inner_initialFluctuationVector D hf]
  rw [← variance_initialTest_sum D hf]
  apply initial_liveMean_clt
  · exact Finset.measurable_sum _ fun i _ => (hm i).const_mul _
  · exact memLp_finsetSum Finset.univ fun i _ => (hf i).const_mul (t i)

/-- The actual initial row laws converge jointly on any finite family of
square-integrable measurable tests, allowing singular covariance matrices. -/
theorem initial_liveMean_vector_clt (D : SamplerData d) {f : ι → Point d → ℝ}
    (hm : ∀ i, Measurable (f i)) (hf : ∀ i, MemLp (f i) 2 D.prior) :
    TendstoInDistribution (initialFluctuationVector D f) atTop id (runLaw D)
      (multivariateGaussian 0 (initialTestCov D f)) := by
  have hmeas (n : ℕ) : AEMeasurable (initialFluctuationVector D f n) (runLaw D n) := by
    unfold initialFluctuationVector
    apply (WithLp.measurable_toLp 2 (ι → ℝ)).comp_aemeasurable
    apply AEMeasurable.of_eval
    intro i
    exact (initial_liveMean_clt D (hm i) (hf i)).forall_aemeasurable n
  apply TendstoInDistribution.of_tendsto_charFun (E := EuclideanSpace ℝ ι) hmeas aemeasurable_id
  intro t
  have hlim := (initialFluctuationVector_projection_clt D hm hf t).tendsto_charFun 1
  have hpos : 0 ≤ t ⬝ᵥ initialTestCov D f *ᵥ t := by
    rw [← variance_initialTest_sum D hf]
    exact variance_nonneg _ _
  simp_rw [fun n => charFun_map_eq_charFun_map_inner_one (hmeas n) t]
  rw [Measure.map_id, charFun_multivariateGaussian (initialTestCov_posSemidef D hf)]
  simpa [charFun_gaussianReal, Real.coe_toNNReal _ hpos] using hlim

/-- The Gaussian limit has the prior test covariance used in the initial
term of the manuscript's covariance formula. -/
theorem initialGaussian_covariance (D : SamplerData d) {f : ι → Point d → ℝ}
    (hf : ∀ i, MemLp (f i) 2 D.prior) (i j : ι) :
    covariance (fun x => x i) (fun x => x j) (multivariateGaussian 0 (initialTestCov D f)) =
      testCov (fun h => ∫ x, h x ∂D.prior) (f i) (f j) := by
  rw [covariance_eval_multivariateGaussian (initialTestCov_posSemidef D hf)]
  exact covariance_eq_sub (hf i) (hf j)

/-- Joint initial-cloud fluctuations evaluated at the backward tests for
possibly different observation times, conditional on backward regularity. -/
theorem initial_backward_vector_clt (M : Model d) {H : ℝ} (hreg : backwardRegular M H)
    (t : ι → ℝ) (ht : ∀ i, t i ∈ Set.Icc 0 H) (f : ι → Point d → ℝ)
    (hm : ∀ i, Measurable (f i)) (hb : ∀ i, ∃ C : ℝ, ∀ x, |f i x| ≤ C) :
    let g := fun i => backward M 0 (t i) (f i)
    TendstoInDistribution (initialFluctuationVector M.toSamplerData g) atTop id
      (runLaw M.toSamplerData) (multivariateGaussian 0 (initialTestCov M.toSamplerData g)) := by
  have h i := hreg (f i) (hm i) (hb i) 0 (t i) le_rfl (ht i).1 (ht i).2
  apply initial_liveMean_vector_clt _ (fun i => (h i).1)
  intro i
  obtain ⟨B, hB⟩ := (h i).2.1
  apply MemLp.of_bound (h i).1.aestronglyMeasurable B
  exact ae_of_all _ fun x => hB 0 ⟨le_rfl, (ht i).1⟩ x

end NestedSampling
