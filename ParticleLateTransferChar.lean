module

public import ParticleLateTransferLaw
import all InitialBirthCLT
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! # Gaussian transfer by characteristic functions

Compare each characteristic function on the original sample space using
the row L² distance. Variance zero is allowed throughout.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking

section Row
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem late_integral_norm_le {X : Ω → ℝ} (hx : MemLp X 2 μ) :
    (∫ ω, ‖X ω‖ ∂μ) ≤ lpNorm X 2 μ := by
  rw [← lpNorm_one_eq_integral_norm hx.aestronglyMeasurable,← toReal_eLpNorm,← toReal_eLpNorm]
  exact ENNReal.toReal_mono hx.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))

private theorem late_char_bound {X Z : Ω → ℝ} (hm : Measurable X) (hm' : Measurable Z)
    (h : MemLp (X-Z) 2 μ) (u : ℝ) :
    dist (charFun (μ.map X) u) (charFun (μ.map Z) u) ≤ |u| * lpNorm (X-Z) 2 μ := by
  have hi {g : Ω → ℝ} (hg : Measurable g) :
      Integrable (fun ω => Complex.exp (((u*g ω : ℝ) : ℂ) * Complex.I)) μ :=
    Integrable.of_bound (by fun_prop) 1
      (ae_of_all _ fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
  rw [dist_eq_norm,charFun_row hm.aemeasurable u,charFun_row hm'.aemeasurable u,
    ← integral_sub (hi hm) (hi hm')]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ ω, |u| * ‖(X-Z) ω‖ ∂μ := by
      refine integral_mono ((hi hm).sub (hi hm')).norm
        (((h.integrable (by norm_num)).norm).const_mul _) ?_
      intro ω
      simp only [Pi.sub_apply]
      have he :
          Complex.exp (((u * X ω : ℝ) : ℂ) * Complex.I) -
            Complex.exp (((u * Z ω : ℝ) : ℂ) * Complex.I) =
          (Complex.exp (Complex.I * ↑(u * (X ω - Z ω))) - 1) *
            Complex.exp (((u * Z ω : ℝ) : ℂ) * Complex.I) := by
        rw [sub_mul,one_mul,← Complex.exp_add]
        congr 2
        push_cast
        ring
      rw [he,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
      simpa only [norm_mul,Real.norm_eq_abs] using
        (Real.norm_exp_I_mul_ofReal_sub_one_le (x := u * (X ω - Z ω)))
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (late_integral_norm_le h) (abs_nonneg _)

end Row

theorem late_gaussian_limit {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X : ∀ n, Ω n → ℝ} {Z : ℕ → ∀ n, Ω n → ℝ} {v : ℕ → ℝ} {V : ℝ}
    (hm : ∀ n, Measurable (X n)) (hm' : ∀ l n, Measurable (Z l n))
    (hmem : ∀ l n, MemLp (X n - Z l n) 2 (μ n))
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ l in atTop, ∀ᶠ n in atTop, lpNorm (X n - Z l n) 2 (μ n) ≤ ε)
    (hd : ∀ l, TendstoInDistribution (Z l) atTop id μ (gaussianReal 0 (v l).toNNReal))
    (hv : ∀ l, 0 ≤ v l) (ht : Tendsto v atTop (𝓝 V)) :
    TendstoInDistribution X atTop id μ (gaussianReal 0 V.toNNReal) := by
  apply TendstoInDistribution.of_tendsto_charFun (fun n => (hm n).aemeasurable) aemeasurable_id
  intro u
  refine late_limit (fun l => (hd l).tendsto_charFun u) ?_ ?_
  · simp_rw [Measure.map_id,charFun_centered _ (hv _) u,
      charFun_centered _ (ge_of_tendsto' ht hv) u]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_exp.continuousAt.tendsto.comp (ht.const_mul _))
  intro ε hε
  have hpos : 0 < |u| + 1 := by positivity
  filter_upwards [hclose _ (div_pos hε hpos)] with l hl
  filter_upwards [hl] with n hn
  refine (late_char_bound (hm n) (hm' l n) (hmem l n) u).trans ?_
  exact (mul_le_mul (le_add_of_nonneg_right zero_le_one) hn lpNorm_nonneg hpos.le).trans
    (mul_div_cancel₀ ε hpos.ne').le

end ParticleReview.Shrinking
