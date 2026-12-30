module

public import ParticleSectionNoise
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Tilting by the observed square sum

For `-1/2 ≤ x` the product `(1+x) exp(x²-x)` is at least one. Its derivative
is `exp(x²-x) x (2x+1)`. A centred unit mark tilted by its own square
therefore has mean at most one, with no variance proxy. The initial labels
give initial wealth at most one. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Real
namespace ParticleReview.Growing
open Pool Menu

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]

/-- The elementary inequality, by monotonicity on each side of zero. -/
theorem exp_sub_sq_le {x : ℝ} (hx : -(1/2) ≤ x) : exp (x - x^2) ≤ 1 + x := by
  let h : ℝ → ℝ := fun y => (1 + y) * exp (y^2 - y)
  have hd (y : ℝ) : HasDerivAt h (exp (y^2 - y) * (y * (2*y+1))) y := by
    have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 y := (hasDerivAt_id y).const_add 1
    have h2 : HasDerivAt (fun y : ℝ => y^2 - y) (2*y - 1) y :=
      ((hasDerivAt_pow 2 y).sub (hasDerivAt_id y)).congr_deriv (by norm_num)
    convert h1.mul h2.exp using 1
    ring
  have hc : Continuous h := continuous_iff_continuousAt.2 fun y => (hd y).continuousAt
  have hdiff : Differentiable ℝ h := fun y => (hd y).differentiableAt
  have h1 : 1 ≤ h x := by
    rcases le_total 0 x with h0 | h0
    · have hm : MonotoneOn h (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0) hc.continuousOn hdiff.differentiableOn
          fun y hy => by
            rw [interior_Ici] at hy
            rw [(hd y).deriv]
            have hy0 : 0 < y := hy
            positivity
      simpa [h] using hm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h0) h0
    · have hm : AntitoneOn h (Set.Icc (-(1/2)) 0) :=
        antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc.continuousOn hdiff.differentiableOn
          fun y hy => by
            rw [interior_Icc] at hy
            rw [(hd y).deriv]
            exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
              (mul_nonpos_of_nonpos_of_nonneg hy.2.le (by linarith [hy.1]))
      simpa [h] using hm ⟨hx, h0⟩ ⟨by norm_num, le_rfl⟩ h0
  calc exp (x - x^2) ≤ exp (x - x^2) * h x := le_mul_of_one_le_right (exp_pos _).le h1
    _ = 1 + x := by
      change exp (x - x^2) * ((1 + x) * exp (x^2 - x)) = 1 + x
      rw [mul_left_comm, ← exp_add, show x - x^2 + (x^2 - x) = 0 by ring, exp_zero, mul_one]

/-- One centred unit mark, tilted by its own observed square. -/
theorem tilted_mean_le (ρ : Measure X) [IsProbabilityMeasure ρ] {f : X → ℝ} {u : ℝ}
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (hu : |u| ≤ 1/2) :
    (∫ x, Real.exp (u * (f x - ∫ y, f y ∂ρ) - u^2 * f x ^ 2) ∂ρ) ≤ 1 := by
  have hi : Integrable f ρ := .of_bound hf.aestronglyMeasurable 1 (ae_of_all _ hb)
  obtain ⟨m, hm⟩ : ∃ m, ∫ y, f y ∂ρ = m := ⟨_, rfl⟩
  rw [hm]
  refine le_trans (b := ∫ x, exp (-(u*m)) * (1 + u * f x) ∂ρ) ?_ ?_
  · refine integral_mono_of_nonneg (ae_of_all _ fun _ => (exp_pos _).le)
      (((integrable_const _).add (hi.const_mul _)).const_mul _) (ae_of_all _ fun x => ?_)
    have h : |u * f x| ≤ 1/2 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hb x)).trans hu
    have he := exp_sub_sq_le (abs_le.mp h).1
    change exp (u * (f x - m) - u^2 * f x^2) ≤ exp (-(u*m)) * (1 + u * f x)
    rw [show u * (f x - m) - u^2 * f x^2 = -(u*m) + (u * f x - (u * f x)^2) by ring, exp_add]
    exact mul_le_mul_of_nonneg_left he (exp_pos _).le
  · rw [integral_const_mul, integral_add (integrable_const _) (hi.const_mul _),
      integral_const_mul, integral_const, probReal_univ, one_smul, hm]
    calc exp (-(u*m)) * (1 + u*m) ≤ exp (-(u*m)) * exp (u*m) :=
          mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (u*m)]) (exp_pos _).le
      _ = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]

omit [MeasurableSpace X] [MeasurableSpace Ω] in
theorem recordSum_zero (z g : X → ℝ) (F : ℝ → X → Ω → X) {n : ℕ} (ζ : DirectNoise X Ω n) :
    recordSum z g (Slice.past z F 0 ζ) = ∑ i, g (ζ.1 i) := by
  simp only [recordSum, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  rfl

/-- The initial wealth is a product over the independent initial labels. -/
theorem tilted_zero (ρ : Measure X) (μ : Measure Ω) [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure μ] {f : X → ℝ} {u : ℝ} (z : X → ℝ) (F : ℝ → X → Ω → X) (n : ℕ)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (hu : |u| ≤ 1/2) :
    (∫ ζ, Real.exp (u * source ρ μ z F f 0 ζ -
      u^2 * recordSum z (fun x => f x ^ 2) (Slice.past z F 0 ζ)) ∂Pool.directLaw ρ μ n) ≤ 1 := by
  let g (x) := exp (u * (f x - ∫ y, f y ∂ρ) - u^2 * f x ^ 2)
  have he (ζ : DirectNoise X Ω n) :
      exp (u * source ρ μ z F f 0 ζ -
        u^2 * recordSum z (fun x => f x ^ 2) (Slice.past z F 0 ζ)) = ∏ i, g (ζ.1 i) := by
    simp only [g, ← exp_sum]
    congr 1
    rw [source, recordSum_zero, recordSum_zero, Finset.range_zero, Finset.sum_empty, sub_zero,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp [Label, population]
  simp_rw [he]
  change (∫ ζ, (fun Y : Label n → X => ∏ i, g (Y i)) ζ.1 ∂
    (Measure.pi fun _ : Label n => ρ).prod (Measure.infinitePi fun _ : ℕ => directEventLaw μ n)) ≤ _
  rw [integral_fun_fst (fun Y : Label n → X => ∏ i, g (Y i)),
    integral_fintype_prod_eq_pow g, probReal_univ, one_smul]
  exact pow_le_one₀ (integral_nonneg fun x => (exp_pos _).le) (tilted_mean_le ρ hf hb hu)

end ParticleReview.Growing
