module

public import ParticleSectionResponseReports

/-! # Total and posterior coordinates on one labelled history

A posterior coordinate uses the common score L of positive mean. Its effective mark is
the centred contrast divided by the prior mean score. A total uses the
original mark. These marks give the cross covariances as well as the
individual variances. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set Filter Topology
namespace ParticleReview.Growing
open Pool Location

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
    {z L : X → ℝ} {F : ℝ → X → Ω → X}

inductive SectionCoordinate (X : Type) [MeasurableSpace X]
  | total (f : X → ℝ) (hf : Measurable f) (bf : ∃ C : ℝ, ∀ x, |f x| ≤ C)
  | posterior (u : X → ℝ) (hu : Measurable u) (bu : ∃ C : ℝ, ∀ x, |u x| ≤ C)

namespace SectionCoordinate

def effective (π : Measure X) (L : X → ℝ) (q : SectionCoordinate X) : X → ℝ :=
  match q with
  | .total f _ _ => f
  | .posterior u _ _ => fun x => (∫ y, L y ∂π)⁻¹ * sectionContrast π L u x

def value (π : Measure X) (z L : X → ℝ) (q : SectionCoordinate X)
    {n : ℕ} (j : ℕ) (P : History X n) : ℝ :=
  Real.sqrt (population n) * match q with
  | .total f _ _ => History.total z f n j P - ∫ x, f x ∂π
  | .posterior u _ _ => History.posterior z L u n j P - sectionPosteriorMean π L u

theorem measurable_effective (π : Measure X) (hL : Measurable L) (q : SectionCoordinate X) :
    Measurable (q.effective π L) := by
  cases q with
  | total _ hf _ => exact hf
  | posterior _ hu _ => exact (hL.mul (hu.sub_const _)).const_mul _

theorem bounded_effective (π : Measure X) (bL : ∃ C : ℝ, ∀ x, |L x| ≤ C)
    (q : SectionCoordinate X) : ∃ C : ℝ, ∀ x, |q.effective π L x| ≤ C := by
  cases q with
  | total _ _ bf => exact bf
  | posterior u _ bu =>
    obtain ⟨A,hA⟩ := bL
    obtain ⟨B,hB⟩ := bu
    refine ⟨|(∫ y, L y ∂π)⁻¹| * (A * (B + |sectionPosteriorMean π L u|)),fun x => ?_⟩
    simp only [effective,sectionContrast,abs_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hA x) ((abs_sub ..).trans (add_le_add (hB x) le_rfl))
        (abs_nonneg _) ((abs_nonneg _).trans (hA x))) (abs_nonneg _)

theorem measurable_value (π : Measure X) (hz : Measurable z) (hL : Measurable L)
    (q : SectionCoordinate X) {n : ℕ} {J : History X n → ℕ} (hm : Measurable J) :
    Measurable (fun P => q.value π z L (J P) P) := by
  cases q with
  | total _ hf _ => exact ((History.measurable_total_index hz hf hm).sub_const _).const_mul _
  | posterior _ hu _ =>
    exact ((History.measurable_posterior_index hz hL hu hm).sub_const _).const_mul _

theorem through (π : Measure X) (z L : X → ℝ) (q : SectionCoordinate X)
    {n j : ℕ} {P R : History X n} (h : Slice.Through P R j) :
    q.value π z L j P = q.value π z L j R := by
  cases q <;> simp only [value,h.total,h.posterior]

theorem measurable_direct (π : Measure X) (hz : Measurable z)
    (hF : Measurable (fun s : ℝ × X × Ω => F s.1 s.2.1 s.2.2))
    (hL : Measurable L) (q : SectionCoordinate X)
    {n : ℕ} {J : DirectNoise X Ω n → ℕ} (hm : Measurable J) :
    Measurable (fun ζ => q.value π z L (J ζ) (directHistory z F n ζ)) := by
  cases q with
  | total _ hf _ => exact ((measurable_row_total hz hF hf hm).sub_const _).const_mul _
  | posterior _ hu _ => exact measurable_sectionPosteriorReport π hz hF hL hu hm

end SectionCoordinate
end ParticleReview.Growing
