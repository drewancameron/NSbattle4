module

public import BackwardNoiseProjection
public import XiCovariance
public import InitialVectorCLT
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! # Finite-dimensional Gaussian limit for the backward driving field -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Matrix Set
open scoped Topology RealInnerProductSpace

namespace NestedSampling

private theorem quadraticForm_eq_sum {ι : Type*} [Fintype ι] (Cov : Matrix ι ι ℝ) (c : ι → ℝ) :
    c ⬝ᵥ Cov *ᵥ c = ∑ i, ∑ j, c i * c j * Cov i j := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Scalar convergence of every deterministic linear combination identifies the limit
of the entire finite vector, including when the covariance matrix is singular. -/
theorem gaussianVector_clt_of_projections {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)] (X : ∀ n, Ω n → ι → ℝ)
    (hm : ∀ n i, AEMeasurable (fun ω => X n ω i) (μ n))
    (Cov : Matrix ι ι ℝ) (hCov : Cov.PosSemidef)
    (hproj : ∀ c : ι → ℝ, TendstoInDistribution (fun n ω => ∑ i, c i * X n ω i) atTop id μ
      (gaussianReal 0 (∑ i, ∑ j, c i * c j * Cov i j).toNNReal)) :
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (X n ω)) atTop id μ
      (multivariateGaussian 0 Cov) := by
  let V := fun n ω => WithLp.toLp 2 (X n ω)
  have hV (n) : AEMeasurable (V n) (μ n) :=
    (WithLp.measurable_toLp 2 (ι → ℝ)).comp_aemeasurable (AEMeasurable.of_eval (hm n))
  apply TendstoInDistribution.of_tendsto_charFun (E := EuclideanSpace ℝ ι) hV aemeasurable_id
  intro t
  have hip n (ω : Ω n) : ⟪V n ω, t⟫ = ∑ i, t i * X n ω i := by
    simp only [V, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have hlim := (hproj t).tendsto_charFun 1
  have hpos : 0 ≤ t ⬝ᵥ Cov *ᵥ t := by
    simpa only [star_trivial] using (posSemidef_iff_dotProduct_mulVec.mp hCov).2 (t : ι → ℝ)
  simp_rw [fun n => charFun_map_eq_charFun_map_inner_one (hV n) t, hip]
  rw [Measure.map_id, charFun_multivariateGaussian hCov]
  simpa [← quadraticForm_eq_sum, charFun_gaussianReal, Real.coe_toNNReal _ hpos] using hlim

variable {d : ℕ}

/-- Symmetry of the prior and live covariances, including for unequal terminal times. -/
theorem xiCov_comm (M : Model d) (t v : ℝ) (f g : Point d → ℝ) :
    xiCov M t f v g = xiCov M v g t f := by
  have hcomm (E : (Point d → ℝ) → ℝ) (u w : Point d → ℝ) : testCov E u w = testCov E w u := by
    simp only [testCov, mul_comm]
  unfold xiCov
  rw [min_comm t v, hcomm _ (backward M 0 t f) (backward M 0 v g)]
  congr 1
  exact integral_congr_ae <| ae_of_all _ fun s => hcomm _ _ _

/-- Covariance matrix of the backward driving field for a finite list of terminal tests. -/
def xiCovMatrix (M : Model d) {H : ℝ} {p : ℕ} (t : Fin p → ClockInterval H)
    (f : Fin p → Point d → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  fun i j => xiCov M (t i) (f i) (t j) (f j)

theorem xiCovMatrix_posSemidef (M : Model d) {m : Point d} (hm : M.V m = 0)
    (hτ : ∀ (a : Ioo (0 : ℝ) 1) (g : Point d → ℝ), Measurable g →
      (∃ B : ℝ, ∀ x, |g x| ≤ B) → tau M a g = M.massAngularTrace m a g)
    {H : ℝ} {p : ℕ} (t : Fin p → ClockInterval H) (f : Fin p → Point d → ℝ)
    (hf : ∀ i, Measurable (f i)) (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    (xiCovMatrix M t f).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    exact xiCov_comm M (t j) (t i) (f j) (f i)
  · intro c
    simpa only [star_trivial, quadraticForm_eq_sum, xiCovMatrix] using
      xiCov_positive_semidefinite M hm hτ p t f c hf bf

/-- Joint convergence of the completed backward driving field at finitely many terminal
times, with the initial and birth fluctuations evaluated on the same actual row. -/
theorem backwardNoise_vector_clt (M : Model d) {m : Point d} (hm : M.V m = 0)
    (hτ : ∀ (a : Ioo (0 : ℝ) 1) (g : Point d → ℝ), Measurable g →
      (∃ B : ℝ, ∀ x, |g x| ≤ B) → tau M a g = M.massAngularTrace m a g)
    {H : ℝ} (hH : 0 ≤ H) {p : ℕ} (t : Fin p → ClockInterval H) (f : Fin p → Point d → ℝ)
    (hf : ∀ i, Measurable (f i)) (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun i => backwardNoise M (t i) (f i) n ω))
      atTop id (runLaw M.toSamplerData) (multivariateGaussian 0 (xiCovMatrix M t f)) := by
  apply gaussianVector_clt_of_projections (runLaw M.toSamplerData)
    (fun n ω i => backwardNoise M (t i) (f i) n ω)
    (fun n i => (backwardNoise_clt M hm hτ (t i).2.1 (f i) (hf i) (bf i)).forall_aemeasurable n)
    _ (xiCovMatrix_posSemidef M hm hτ t f hf bf)
  exact backwardNoise_projection_clt M hm hτ hH t f hf bf

end NestedSampling
