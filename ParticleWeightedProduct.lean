module

public import ParticleIntrinsicRank

/-! # Products of a radial mark and a bounded auxiliary weight

A mark of the Lomax coordinate may be unbounded. Multiplying it by a
measurable weight of the independent coordinate bounded by one keeps
integrability, the zero mean and the second moment bound under the
product prior.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Intrinsic

variable {Y : Type*} [MeasurableSpace Y]

omit [MeasurableSpace Y] in
private theorem sq_le_one_of_abs {g : Y → ℝ} (bg : ∀ y, |g y| ≤ 1) (y : Y) :
    g y ^ 2 ≤ 1 := by
  have h := bg y
  rw [abs_le] at h
  nlinarith [h.1, h.2]

private theorem weight_integrable (ν : Measure Y) [IsProbabilityMeasure ν] {g : Y → ℝ}
    (hg : Measurable g) (bg : ∀ y, |g y| ≤ 1) : Integrable g ν :=
  (integrable_const (1:ℝ)).mono' hg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using bg y)

theorem product_integrable (ν : Measure Y) [IsProbabilityMeasure ν] {f : ℝ → ℝ} {g : Y → ℝ}
    (hi : Integrable f radial) (hg : Measurable g) (bg : ∀ y, |g y| ≤ 1) :
    Integrable (fun x : ℝ × Y => f x.1 * g x.2) (prior ν) :=
  hi.mul_prod (weight_integrable ν hg bg)

theorem tail_product (ν : Measure Y) [IsProbabilityMeasure ν] {f : ℝ → ℝ} {g : Y → ℝ}
    (hf : Measurable f) (hi : Integrable f radial) (h0 : (∫ t, f t ∂radial) = 0)
    (h2 : Integrable (fun t => f t ^ 2) radial) (hg : Measurable g)
    (bg : ∀ y, |g y| ≤ 1) :
    let F := fun x : ℝ × Y => f x.1 * g x.2
    Measurable F ∧ Integrable F (prior ν) ∧ (∫ x, F x ∂prior ν) = 0 ∧
      Integrable (fun x => F x ^ 2) (prior ν) ∧
      (∫ x, F x ^ 2 ∂prior ν) ≤ ∫ t, f t ^ 2 ∂radial := by
  intro F
  have hg2 : Measurable fun y => g y ^ 2 := hg.pow_const 2
  have bg2 : ∀ y, |g y ^ 2| ≤ 1 := fun y => by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact sq_le_one_of_abs bg y
  have hsq : (fun x : ℝ × Y => F x ^ 2) = fun x : ℝ × Y => f x.1 ^ 2 * g x.2 ^ 2 := by
    funext x
    simp only [F]
    ring
  have hw : (∫ y, g y ^ 2 ∂ν) ≤ 1 := by
    calc (∫ y, g y ^ 2 ∂ν) ≤ ∫ _, (1:ℝ) ∂ν :=
          integral_mono (weight_integrable ν hg2 bg2) (integrable_const _)
            (sq_le_one_of_abs bg)
      _ = 1 := by simp
  refine ⟨(hf.comp measurable_fst).mul (hg.comp measurable_snd),
    product_integrable ν hi hg bg, ?_, ?_, ?_⟩
  · change (∫ x : ℝ × Y, f x.1 * g x.2 ∂radial.prod ν) = 0
    rw [integral_prod_mul, h0, zero_mul]
  · rw [hsq]
    exact product_integrable ν h2 hg2 bg2
  · rw [hsq]
    change (∫ x : ℝ × Y, f x.1 ^ 2 * g x.2 ^ 2 ∂radial.prod ν) ≤ _
    rw [integral_prod_mul (fun t => f t ^ 2) (fun y => g y ^ 2)]
    exact mul_le_of_le_one_right (integral_nonneg fun t => sq_nonneg (f t)) hw
