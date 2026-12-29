module

public import ParticleMeshJoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Conditional characteristic comparison on a bounded row

Use a contracting quadratic factor per event. Only comparison against the
same factors is needed for factorization, so no variance Riemann sum enters.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ}

theorem mesh_char_comparison (D : SamplerData d) (n K : ℕ)
    (L : ℕ → Noise D n → ℂ) (hL : ∀ k, Measurable[completedFiltration D n k] (L k))
    (bL : ∀ k ω, ‖L k ω‖ ≤ 1)
    (X : ℕ → Noise D n → ℝ) (hm : ∀ k, Measurable[completedFiltration D n (k+1)] (X k))
    {B : ℝ} (hb : ∀ k ω, |X k ω| ≤ B)
    (hz : ∀ k, (runLaw D n)[X k | completedFiltration D n k] =ᵐ[runLaw D n] 0)
    (u : ℝ) (v : ℕ → ℝ) (hv : ∀ k, 0 ≤ v k) (bv : ∀ k, (u^2/2)*v k ≤ 1) :
    let μ := runLaw D n
    let F := completedFiltration D n
    ‖(∫ ω, L K ω * Complex.exp ((u * ∑ k ∈ Finset.range K, X k ω : ℝ) * Complex.I) ∂μ) -
      (∫ ω, L 0 ω ∂μ) * ∏ k ∈ Finset.range K, ((1 - (u^2/2)*v k : ℝ) : ℂ)‖ ≤
      meshDrift D n K L + |u| * B * meshVariation D n K L +
      (K * ((|u| * B)^3 * Real.exp (|u| * B)) +
        (u^2/2) * ∑ k ∈ Finset.range K, ∫ ω, |μ[X k * X k | F k] ω - v k| ∂μ) := by
  intro μ F
  let Y (k : ℕ) (ω : Noise D n) := Complex.exp ((u * X k ω : ℝ) * Complex.I)
  have hY (k) : Measurable[F (k+1)] (Y k) := Complex.continuous_exp.measurable.comp
    ((Complex.continuous_ofReal.measurable.comp ((hm k).const_mul u)).mul_const _)
  have bY (k ω) : ‖Y k ω‖ ≤ 1 := (Complex.norm_exp_ofReal_mul_I _).le
  have br k ω : ‖Y k ω - 1‖ ≤ |u| * B := by
    unfold Y
    rw [mul_comm _ Complex.I]
    exact (Real.norm_exp_I_mul_ofReal_sub_one_le (x := u * X k ω)).trans
      (by rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hb k ω) (abs_nonneg _))
  let a := u^2/2
  have ha : 0 ≤ a := by unfold a; positivity
  let z (k : ℕ) : ℂ := ↑(1 - a * v k : ℝ)
  have bz k : ‖z k‖ ≤ 1 := by
    rw [show z k = ↑(1 - a * v k : ℝ) from rfl, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (bv k))]
    exact sub_le_self _ (mul_nonneg ha (hv k))
  have he (ω : Noise D n) :
      Complex.exp ((u * ∑ k ∈ Finset.range K, X k ω : ℝ) * Complex.I) =
      ∏ k ∈ Finset.range K, Y k ω := by
    simp only [Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum, Y]
  simp_rw [he]
  have hp := mesh_product_error D n K L hL bL Y hY bY br z bz
  refine hp.trans ?_
  refine add_le_add le_rfl ?_
  let c := (|u| * B)^3 * Real.exp (|u| * B)
  have bound k : (∫ ω, ‖μ[Y k | F k] ω - z k‖ ∂μ) ≤ c +
      a * ∫ ω, |μ[X k * X k | F k] ω - v k| ∂μ := by
    let V := μ[X k * X k | F k]
    have iV : Integrable V μ := integrable_condExp
    have iR : Integrable (fun ω => a * |μ[X k * X k | F k] ω - v k|) μ := ((iV.sub (integrable_const (v k))).abs).const_mul a
    rw [← integral_const_mul, ← show (∫ _ : Noise D n, c ∂μ) = c by simp,
      ← integral_add (integrable_const _) iR]
    refine integral_mono_ae
      ((integrable_condExp (f := Y k) (m := F k) (μ := μ)).sub (integrable_const _)).norm
      ((integrable_const _).add iR) ?_
    filter_upwards [conditional_charFun_quadratic (F.le k) ((hm k).mono (F.le _) le_rfl)
      (hb k) (hz k) u] with ω hω
    refine (norm_sub_le_norm_sub_add_norm_sub _ (1 - (a : ℂ) * (V ω : ℂ)) _).trans
      (add_le_add hω ?_)
    change ‖(1 - (a : ℂ) * (V ω : ℂ)) - z k‖ ≤ a * |V ω - v k|
    rw [show (1 - (a : ℂ) * (V ω : ℂ)) - z k = -((a : ℂ) * ↑(V ω - v k)) by
        unfold z; push_cast; ring,
      norm_neg, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg ha]
  exact (Finset.sum_le_sum fun k _ => bound k).trans_eq (by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, c, a, μ, F]; ring)

/-- For a centred initial test the norm alone suffices. -/
theorem mesh_char_error (D : SamplerData d) (n K : ℕ)
    (L : ℕ → Noise D n → ℂ) (hL : ∀ k, Measurable[completedFiltration D n k] (L k))
    (bL : ∀ k ω, ‖L k ω‖ ≤ 1)
    (X : ℕ → Noise D n → ℝ) (hm : ∀ k, Measurable[completedFiltration D n (k+1)] (X k))
    {B : ℝ} (hb : ∀ k ω, |X k ω| ≤ B)
    (hz : ∀ k, (runLaw D n)[X k | completedFiltration D n k] =ᵐ[runLaw D n] 0)
    (u : ℝ) (v : ℕ → ℝ) (hv : ∀ k, 0 ≤ v k) (bv : ∀ k, (u^2/2)*v k ≤ 1) :
    let μ := runLaw D n
    let F := completedFiltration D n
    ‖∫ ω, L K ω * Complex.exp ((u * ∑ k ∈ Finset.range K, X k ω : ℝ) * Complex.I) ∂μ‖ ≤
      ‖∫ ω, L 0 ω ∂μ‖ + (meshDrift D n K L + |u| * B * meshVariation D n K L +
      (K * ((|u| * B)^3 * Real.exp (|u| * B)) +
        (u^2/2) * ∑ k ∈ Finset.range K, ∫ ω, |μ[X k * X k | F k] ω - v k| ∂μ)) := by
  intro μ F
  let a := u^2/2
  have ha : 0 ≤ a := by unfold a; positivity
  let z (k : ℕ) : ℂ := ↑(1 - a * v k : ℝ)
  have bz k : ‖z k‖ ≤ 1 := by
    rw [show z k = ↑(1 - a * v k : ℝ) from rfl, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (bv k))]
    exact sub_le_self _ (mul_nonneg ha (hv k))
  have hp := mesh_char_comparison D n K L hL bL X hm hb hz u v hv bv
  refine (norm_le_norm_sub_add _ ((∫ ω, L 0 ω ∂μ) * ∏ k ∈ Finset.range K, z k)).trans ?_
  rw [add_comm, norm_mul, norm_prod]
  refine add_le_add (mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun k _ => bz k))) hp

end ParticleReview.Shrinking
