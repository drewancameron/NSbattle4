module

public import RefreshGaussian
public import KernelInvariance

/-! # Detailed balance of the unconstrained Gaussian Metropolis refresh -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace NestedSampling
variable {d : ℕ}

/-- Convert the bounded-test form of detailed balance into the rectangle
identity in mathlib. The kernel may charge the diagonal. -/
theorem refresh_reversible_of_swap (M : Model d) (R : Kernel (Point d) (Point d))
    [IsMarkovKernel R]
    (hswap : ∀ (f g : Point d → ℝ), Measurable f → Measurable g →
      (∀ x, |f x| ≤ 1) → (∀ x, |g x| ≤ 1) →
      (∫ x, g x * (∫ y, f y ∂R x) ∂M.prior) = ∫ x, f x * (∫ y, g y ∂R x) ∂M.prior) :
    R.IsReversible M.prior := by
  let w (A : Set (Point d)) := A.indicator (1 : Point d → ℝ)
  have hw (A : Set (Point d)) (x : Point d) : |w A x| ≤ 1 := by
    by_cases h : x ∈ A <;> simp [w,h]
  have he (A B : Set (Point d)) (hA : MeasurableSet A) (hB : MeasurableSet B) :
      (∫⁻ x in A, R x B ∂M.prior) =
        ENNReal.ofReal (∫ x, w A x * (∫ y, w B y ∂R x) ∂M.prior) := by
    have hi : Integrable (fun x => (R x).real B) (M.prior.restrict A) := by
      refine .of_bound (R.measurable_coe hB).ennreal_toReal.aestronglyMeasurable 1
        (ae_of_all _ fun x => ?_)
      simpa only [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg] using
        (measureReal_le_one (μ := R x) (s := B))
    have hs : (fun x => w A x * (∫ y, w B y ∂R x)) = A.indicator (fun x => (R x).real B) := by
      funext x
      unfold w
      rw [integral_indicator_one hB]
      by_cases h : x ∈ A <;> simp [h]
    rw [hs, integral_indicator hA,
      ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => measureReal_nonneg)]
    exact lintegral_congr fun x => (ofReal_measureReal (μ := R x) (s := B)).symm
  intro A B hA hB
  rw [he A B hA hB,he B A hB hA,
    hswap (w B) (w A) (measurable_one.indicator hB) (measurable_one.indicator hA) (hw B) (hw A)]

/-- The prior Gaussian Metropolis move at likelihood level zero satisfies
detailed balance. At mass cutoff one every physical position is admitted. -/
theorem gaussianRefresh_reversible (M : Model d) :
    (metropolisKernel M.toSamplerData 0).IsReversible M.prior := by
  apply refresh_reversible_of_swap
  intro f g hf hg hB hC
  simp_rw [integral_gaussianRefresh_eq_attemptTest M f hf hB,
    integral_gaussianRefresh_eq_attemptTest M g hg hC]
  have h := integral_mul_attemptTest_swap M 1 hf hg hB hC
  rw [show {x | M.mass x < 1} = univ from eq_univ_of_forall M.mass_lt_one,
    Measure.restrict_univ] at h
  exact h

end NestedSampling
