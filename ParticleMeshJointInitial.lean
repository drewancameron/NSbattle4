module

public import ParticleMeshJoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Pi

/-! # The initial rare product and empirical phase on the same cloud -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking

private theorem diff_pow_le {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (k : ℕ) :
    ‖z^k - w^k‖ ≤ k * ‖z-w‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ, add_mul, one_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (w^k*z) _).trans ?_
    rw [← sub_mul, ← mul_sub, norm_mul, norm_mul, norm_pow]
    exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) hz).trans ih)
      (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hw))

private theorem mixed_mean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f g : Ω → ℂ} (hf : Measurable f) (hg : Measurable g)
    (bf : ∀ x, ‖f x‖ ≤ 1) (bg : ∀ x, ‖g x‖ ≤ 1) {r : ℝ} (br : ∀ x, ‖g x - 1‖ ≤ r)
    (k : ℕ) :
    ‖(∫ x, f x * g x ∂μ)^k - (∫ x, f x ∂μ)^k * (∫ x, g x ∂μ)^k‖ ≤
      k * (2*r * ∫ x, ‖f x - 1‖ ∂μ) := by
  have hi : Integrable f μ := .of_bound hf.aestronglyMeasurable 1 (ae_of_all _ bf)
  have hj : Integrable g μ := .of_bound hg.aestronglyMeasurable 1 (ae_of_all _ bg)
  have hfg : Integrable (fun x => f x * g x) μ :=
    hj.bdd_mul hf.aestronglyMeasurable (ae_of_all _ bf)
  have one {Y : Ω → ℂ} (b : ∀ x, ‖Y x‖ ≤ 1) : ‖∫ x, Y x ∂μ‖ ≤ 1 := by
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ b)
  let m := ∫ x, g x ∂μ
  have hm : ‖m - 1‖ ≤ r := by
    simpa [integral_sub hj (integrable_const _), m] using
      norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => g x - 1) (ae_of_all _ br)
  rw [← mul_pow]
  refine (diff_pow_le (one (Y := fun x => f x * g x) fun x => by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (bf x)).trans (bg x))
    (by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (one bf)).trans (one bg))
    k).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have hr : Integrable (fun x => f x * g x - f x * m - (g x - m)) μ :=
    (hfg.sub (hi.mul_const m)).sub (hj.sub (integrable_const _))
  have he : (∫ x, f x * g x ∂μ) - (∫ x, f x ∂μ) * m =
      ∫ x, f x * g x - f x * m - (g x - m) ∂μ := by
    have ia : Integrable (fun x => f x * g x - f x * m) μ := hfg.sub (hi.mul_const m)
    have ib : Integrable (fun x => g x - m) μ := hj.sub (integrable_const _)
    rw [integral_sub ia ib,
      integral_sub hfg (hi.mul_const m), integral_sub hj (integrable_const _),
      integral_mul_const]
    simp [m]
  change ‖(∫ x, f x * g x ∂μ) - (∫ x, f x ∂μ) * m‖ ≤ _
  rw [he, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono hr.norm (((hi.sub (integrable_const _)).norm).const_mul _) ?_)
  intro x
  change ‖f x * g x - f x * m - (g x - m)‖ ≤ 2*r*‖f x - 1‖
  rw [show f x * g x - f x * m - (g x - m) = (g x - m) * (f x - 1) by ring, norm_mul]
  exact mul_le_mul_of_nonneg_right ((norm_sub_le_norm_sub_add_norm_sub _ 1 _).trans
    ((add_le_add (br x) (by rw [norm_sub_rev]; exact hm : ‖1-m‖ ≤ r)).trans_eq
      (two_mul r).symm)) (norm_nonneg _)

variable {d : ℕ} (D : SamplerData d)

/-- Phase of a root-population centred initial empirical mean. -/
def meshInitialPhase (g : Point d → ℝ) (u : ℝ) (n : ℕ) (ω : Noise D n) : ℂ :=
  Complex.exp ((u * (Real.sqrt (population n) *
    (liveMean D n ω 0 g - ∫ x, g x ∂D.prior)) : ℝ) * Complex.I)

theorem meshInitialPhase_measurable {g : Point d → ℝ} (hg : Measurable g) (u : ℝ) (n : ℕ) :
    Measurable[completedFiltration D n 0] (meshInitialPhase D g u n) := by
  have hm : Measurable[completedFiltration D n 0] (fun ω : Noise D n => ω.1) :=
    (comap_measurable (completedHistory D n 0)).fst
  have h : Measurable[completedFiltration D n 0] (fun ω => liveMean D n ω 0 g) :=
    (Finset.measurable_sum _ fun i _ => hg.comp ((measurable_pi_apply i).comp hm)).div_const _
  exact Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp
    (((h.sub_const _).const_mul _).const_mul u)).mul_const _)

/-- Decorrelation of a multiplicative test from a bounded empirical phase.
The mean absolute discrepancy of one factor need only be o(1/√N). -/
theorem phase_initial_limit {g : Point d → ℝ} (hg : Measurable g) {B : ℝ} (bg : ∀ x, |g x| ≤ B)
    (u : ℝ) (f : ℕ → Point d → ℂ) (hf : ∀ n, Measurable (f n))
    (bf : ∀ n x, ‖f n x‖ ≤ 1)
    (ha : Tendsto (fun n => Real.sqrt (population n) * (∫ x, ‖f n x - 1‖ ∂D.prior)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, ((∏ i : Label n, f n (ω.1 i)) -
      (∫ x, f n x ∂D.prior)^(n+2)) * meshInitialPhase D g u n ω ∂runLaw D n) atTop (𝓝 0) := by
  let m := ∫ y, g y ∂D.prior
  let Y n x := Complex.exp ((u / Real.sqrt (population n) * (g x - m) : ℝ) * Complex.I)
  have hN n : 0 < population n := by unfold population; positivity
  have hm : |m| ≤ B := by
    simpa [Real.norm_eq_abs,m] using norm_integral_le_of_norm_le_const (μ := D.prior)
      (f := g) (ae_of_all _ bg)
  have hr := ha.const_mul (2 * (|u| * (2*B)))
  rw [mul_zero] at hr
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hr
  have hy : Measurable (Y n) := by unfold Y; fun_prop
  have by' x : ‖Y n x‖ ≤ 1 := (Complex.norm_exp_ofReal_mul_I _).le
  have ht x : ‖Y n x - 1‖ ≤ |u| * (2*B) / Real.sqrt (population n) := by
    unfold Y
    rw [mul_comm _ Complex.I]
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := _)).trans ?_
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((abs_sub ..).trans (by linarith [bg x])) (abs_nonneg _)) (Real.sqrt_nonneg _)
  have hp (ω : Noise D n) : meshInitialPhase D g u n ω = ∏ i : Label n, Y n (ω.1 i) := by
    simp only [Y, ← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.mul_sum,
      meshInitialPhase, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    congr 3
    change u * (Real.sqrt (population n) * ((∑ i, g (ω.1 i)) / population n - m)) = _
    rw [show (↑(Finset.univ : Finset (Label n)).card : ℝ) = population n by simp [Label,population]]
    have hs := Real.sqrt_pos.mpr (hN n)
    field_simp [(hN n).ne', hs.ne']
    rw [Real.sq_sqrt (hN n).le]
  have hi : Integrable (meshInitialPhase D g u n) (runLaw D n) :=
    .of_bound ((meshInitialPhase_measurable D hg u n).mono ((completedFiltration D n).le 0)
      le_rfl).aestronglyMeasurable 1 (ae_of_all _ fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
  have hj : Integrable (fun ω => (∏ i : Label n, f n (ω.1 i)) * meshInitialPhase D g u n ω)
      (runLaw D n) := by
    refine hi.bdd_mul (Finset.measurable_prod _ (fun i _ => (hf n).comp
      ((measurable_pi_apply i).comp measurable_fst))).aestronglyMeasurable
      (c := 1) (ae_of_all _ fun ω => ?_)
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => bf n _)
  have iid (G : Point d → ℂ) :
      (∫ ω, ∏ i : Label n, G (ω.1 i) ∂runLaw D n) = (∫ x, G x ∂D.prior)^(n+2) := by
    unfold runLaw
    rw [integral_fun_fst (fun X : Label n → Point d => ∏ i, G (X i))]
    simpa [Label] using (integral_fintype_prod_eq_pow (ι := Label n) (μ := D.prior) G)
  simp_rw [sub_mul]
  rw [integral_sub hj (hi.const_mul _), integral_const_mul]
  simp_rw [hp, ← Finset.prod_mul_distrib]
  rw [iid (fun x => f n x * Y n x), iid (Y n)]
  refine (mixed_mean D.prior (hf n) hy (bf n) by' ht (n+2)).trans ?_
  rw [show (↑(n+2 : ℕ) : ℝ) = population n by simp [population]]
  have hs := Real.sqrt_pos.mpr (hN n)
  apply le_of_eq
  field_simp
  rw [Real.sq_sqrt (hN n).le]
  ring

theorem phase_small_of_rare {f : ℕ → Point d → ℂ} {A : ℝ}
    (ha : ∀ᶠ n in atTop, population n * (∫ x, ‖f n x - 1‖ ∂D.prior) ≤ A) :
    Tendsto (fun n => Real.sqrt (population n) * (∫ x, ‖f n x - 1‖ ∂D.prior)) atTop (𝓝 0) := by
  have htop : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun _ => mul_nonneg (Real.sqrt_nonneg _)
    (integral_nonneg fun _ => norm_nonneg _)) ?_ ((Real.tendsto_sqrt_atTop.comp htop).const_div_atTop A)
  filter_upwards [ha] with n hn
  have hp : 0 < population n := by unfold population; positivity
  rw [Function.comp_apply, le_div_iff₀' (Real.sqrt_pos.mpr hp), ← mul_assoc, Real.mul_self_sqrt hp.le]
  exact hn

/-- The initial covariance of a product with the empirical phase, for rare
factors equal to one up to an L¹ discrepancy of order 1/N. -/
theorem mesh_initial_limit {g : Point d → ℝ} (hg : Measurable g) {B : ℝ} (bg : ∀ x, |g x| ≤ B)
    (u : ℝ) (f : ℕ → Point d → ℂ) (hf : ∀ n, Measurable (f n))
    (bf : ∀ n x, ‖f n x‖ ≤ 1) {A : ℝ}
    (ha : ∀ᶠ n in atTop, population n * (∫ x, ‖f n x - 1‖ ∂D.prior) ≤ A) :
    Tendsto (fun n => ∫ ω, ((∏ i : Label n, f n (ω.1 i)) -
      (∫ x, f n x ∂D.prior)^(n+2)) * meshInitialPhase D g u n ω ∂runLaw D n) atTop (𝓝 0) := by
  exact phase_initial_limit D hg bg u f hf bf (phase_small_of_rare D ha)

end ParticleReview.Shrinking
