module

public import ParticleMeshJointApprox
public import ParticleMeshGrid
public import ParticleMeshTail

/-! # Discounted tails of the rank Laplace transform

All comparisons hold for any measurable late index, even one chosen
using the future. The first strict hit is one such index.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {a t : ℝ}

/-- One-sided estimate with no ordering of the two arguments required. -/
private theorem mesh_exp_sub_le (ht : 0 ≤ t) {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    Real.exp (-t * x) - Real.exp (-t * y) ≤ t * |x-y| := by
  have he : 1 - Real.exp (t * (x-y)) ≤ t * |x-y| := by
    have h := mul_le_mul_of_nonneg_left (neg_le_abs (x-y)) ht
    linarith only [h, Real.add_one_le_exp (t*(x-y))]
  rw [show -t*y = -t*x + t*(x-y) by ring, Real.exp_add]
  have hh := mul_le_mul_of_nonneg_left he (Real.exp_nonneg (-t*x))
  have hb := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hx)
  linarith only [hh, mul_le_of_le_one_left (mul_nonneg ht (abs_nonneg (x-y))) hb]

theorem mesh_exp_lipschitz (ht : 0 ≤ t) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-t*x) - Real.exp (-t*y)| ≤ t * |x-y| := by
  refine abs_sub_le_iff.mpr ⟨mesh_exp_sub_le ht hx y,?_⟩
  rw [abs_sub_comm]
  exact mesh_exp_sub_le ht hy x

/-- The real Laplace transform, embedded in the scalar field of the
characteristic function. -/
def meshLaplace (a t : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) : ℂ :=
  Real.exp (-t * meshTotal M a n ω k)

theorem meshLaplace_le (a : ℝ) (ht : 0 ≤ t) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    ‖meshLaplace M a t n ω k‖ ≤ 1 := by
  rw [meshLaplace, Complex.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (meshTotal_nonneg ..))

theorem measurable_meshLaplace (a t : ℝ) (n : ℕ) {k : Noise M.toSamplerData n → ℕ}
    (hk : Measurable k) : Measurable (fun ω => meshLaplace M a t n ω (k ω)) := by
  have hm := (measurable_from_prod_countable_left
    (f := fun z : Noise M.toSamplerData n × ℕ => meshTotal M a n z.1 z.2)
    (measurable_meshTotal M a n)).comp (measurable_id.prodMk hk)
  exact Complex.continuous_ofReal.measurable.comp
    (Real.continuous_exp.measurable.comp (hm.const_mul _))

theorem meshLaplace_integrable (a : ℝ) (ht : 0 ≤ t) (n : ℕ)
    {k : Noise M.toSamplerData n → ℕ} (hk : Measurable k) :
    Integrable (fun ω => meshLaplace M a t n ω (k ω)) (runLaw M.toSamplerData n) :=
  .of_bound (measurable_meshLaplace M a t n hk).aestronglyMeasurable 1
    (ae_of_all _ fun ω => meshLaplace_le M a ht n ω _)

/-- Uniformly over all measurable choices of a late event on a row. -/
theorem meshLaplace_uniform (ha : 0 ≤ a) (ht : 0 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ n in atTop,
      ∀ k : Noise M.toSamplerData n → ℕ, Measurable k → (∀ ω, completed n j ≤ k ω) →
      (∫ ω, ‖meshLaplace M a t n ω (k ω) - meshLaplace M a t n ω (completed n j)‖
        ∂runLaw M.toSamplerData n) ≤ ε := by
  have hp : 0 < t + 1 := by positivity
  have he : 0 < ε / 3 := by positivity
  filter_upwards [meshTotal_tail M ha (div_pos he hp) he] with j hj
  filter_upwards [hj] with n hn
  intro k hk hl
  have h := mesh_bounded_L1 (μ := runLaw M.toSamplerData n) (measurable_meshLaplace M a t n hk)
    (measurable_meshLaplace M a t n (measurable_const (a := completed n j)))
    (fun ω => meshLaplace_le M a ht n ω _) (fun ω => meshLaplace_le M a ht n ω _) he
  refine h.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((measureReal_mono ?_).trans hn) zero_le_two)).trans_eq (by ring))
  intro ω hw
  refine ⟨k ω,hl ω,?_⟩
  change ε/3 ≤ ‖meshLaplace M a t n ω (k ω) - meshLaplace M a t n ω (completed n j)‖ at hw
  rw [meshLaplace, meshLaplace, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hw
  exact (div_le_iff₀' hp).mpr ((hw.trans
    (mesh_exp_lipschitz ht (meshTotal_nonneg ..) (meshTotal_nonneg ..))).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)))

variable {K : ∀ n, Noise M.toSamplerData n → ℕ}

/-- Population limit after fixing a sufficiently late prefix. -/
theorem meshLaplace_tail (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hm : ∀ n, Measurable (K n)) (hl : ∀ j : ℕ, ∀ᶠ n in atTop, ∀ ω, completed n j ≤ K n ω)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ n in atTop,
      (∫ ω, ‖meshLaplace M a t n ω (K n ω) - meshLaplace M a t n ω (completed n j)‖
        ∂runLaw M.toSamplerData n) ≤ ε := by
  filter_upwards [meshLaplace_uniform M ha ht hε] with j hj
  filter_upwards [hj,hl j] with n hn hl'
  exact hn _ (hm n) hl'

end ParticleReview.Shrinking
