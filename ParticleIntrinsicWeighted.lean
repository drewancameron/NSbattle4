module

public import ParticleIntrinsicRatio
public import ParticleIntrinsicFourth
public import ParticleIntrinsicUpgrade

/-! # A weighted posterior with an unbounded observable

For a bounded numerator mark, return the original ratio's weak law
together with actual moments after clipping the final ratio at ±N.
The clipping leaves the search and its fallback unchanged. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview.Intrinsic

def Weighted {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)] (Y : ∀ n, Ω n → ℝ) (c V : ℝ) : Prop :=
  TendstoInDistribution (fun n ζ => Real.sqrt (population n) * (Y n ζ - c))
    atTop id μ (gaussianReal 0 V.toNNReal) ∧
  Mix.Report μ (fun n ζ => cap n (Y n ζ)) c V

end ParticleReview.Intrinsic

namespace ParticleReview.Menu.Lift.Stopped
open Intrinsic
variable {d : ℕ} {E : Type*} [MeasurableSpace E] [MeasurableEq E]
    {ι : Type} [MeasurableSpace ι] {M : Model d} {π : Measure E} [IsProbabilityMeasure π]
    {z L u : E → ℝ} {K : ι → Fin M.T → Kernel E E}
    {D : Lift M π z K} [D.Joint] [D.Stable] [D.Controlled]
    {i : ℝ → ι} {Q : Selector E ι → Prop} {δ t B : ℝ}

/-- One variance works for the two reports, both searches and every tracking selector. -/
theorem weighted (h : D.Stopped L i δ t Q) (hL : Measurable L) (h0 : ∀ y, 0 ≤ L y)
    (hb : ∀ y, |L y| ≤ B) (hδ : 0 < δ) (hm : 0 < ∫ y, L y ∂π)
    (hu : Measurable u) (bu : ∃ U : ℝ, ∀ y, |L y * u y| ≤ U) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ C, Q C →
      let R := fun J : ∀ n, TargetNoise M E n → ℕ =>
        Weighted (targetLaw M π) (fun n ζ => D.targetPosterior C L u n ζ (J n ζ))
          ((∫ y, L y * u y ∂π) / (∫ y, L y ∂π)) V
      R (D.targetIndex C L δ) ∧ ∀ H : ℕ → ℝ, (∃ b > t, ∀ᶠ n in atTop, b ≤ H n) →
        R (fun n => D.deadlineIndex C L δ (H n) n) := by
  obtain ⟨V,hV,both⟩ := h.weighted_posterior hL h0 hb hδ hm hu bu
  obtain ⟨_,bu⟩ := bu
  refine ⟨V,hV,fun C hC => ?_⟩
  obtain ⟨w₁,w₂⟩ := both C hC
  obtain ⟨b₁,b₂⟩ := h.capped_fourth hL h0 hb hδ hm C hu bu
  exact ⟨⟨w₁,cap_report hV (fun n => D.measurable_targetPosterior_index C hL hu
    (D.measurable_targetIndex C hL δ n)) w₁ b₁⟩,fun H hH =>
    ⟨w₂ H hH,cap_report hV (fun n => D.measurable_targetPosterior_index C hL hu
      (D.measurable_deadlineIndex C hL δ (H n) n)) (w₂ H hH) (b₂ H hH)⟩⟩

end ParticleReview.Menu.Lift.Stopped
