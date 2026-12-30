module

public import ParticleMenuNativeSpread
public import ParticleMenuCutMoments

/-! # Fluid crossing on the native state space

The likelihood can vanish outside a strict rank interval. The interval
condition holds under the target prior, and its pullback needs only the
almost sure rank identity of the lift. No selector enters the crossing. -/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory ProbabilityTheory
namespace ParticleReview.Menu

variable {E : Type*} [MeasurableSpace E]

def gapCentre (π : Measure E) (z L : E → ℝ) (δ s : ℝ) : ℝ :=
  (1 + δ) * (r s * cutMean π z L s) - δ * (∫ x, L x ∂π)

namespace Lift
variable {d : ℕ} {M : Model d} {ι : Type} {π : Measure E} {z L u : E → ℝ}
    {K : ι → Fin M.T → Kernel E E} (D : Lift M π z K) {B a δ : ℝ}

theorem integral_comp (hu : Measurable u) :
    (∫ x, (u ∘ D.encode) x ∂M.prior) = ∫ y, u y ∂π := by
  conv_rhs => rw [← D.map_prior]
  exact (integral_map D.measurable_encode.aemeasurable hu.aestronglyMeasurable).symm

theorem gap_eq (hz : Measurable z) (hL : Measurable L) (δ s : ℝ) :
    zeroGapCentre M (L ∘ D.encode) δ s = gapCentre π z L δ s := by
  rw [zeroGapCentre, D.fluidLiveMean_eq_cutMean hz hL, D.integral_comp hL, gapCentre]

theorem positive_iff_mass (hs : ∀ᵐ y ∂π, 0 < L y ↔ z y < a) :
    ∀ᵐ x ∂M.prior, 0 < (L ∘ D.encode) x ↔ M.mass x < a := by
  have h : ∀ᵐ y ∂M.prior.map D.encode, 0 < L y ↔ z y < a := by rwa [D.map_prior]
  filter_upwards [ae_of_ae_map D.measurable_encode.aemeasurable h, D.rank_encode] with x hx he
  rw [← he]
  exact hx

/-- Strict signs on both sides of the unique positive crossing. -/
theorem crossing (_hz : Measurable z) (hL : Measurable L) (h0 : ∀ y, 0 ≤ L y)
    (hb : ∀ y, |L y| ≤ B) (ha : 0 < a) (ha1 : a ≤ 1)
    (hs : ∀ᵐ y ∂π, 0 < L y ↔ z y < a) (hδ : 0 < δ) :
    0 < (∫ x, (L ∘ D.encode) x ∂M.prior) ∧
    ∃ t : ℝ, 0 < t ∧ zeroGapCentre M (L ∘ D.encode) δ t = 0 ∧
      (∀ s : ℝ, 0 ≤ s → s < t → 0 < zeroGapCentre M (L ∘ D.encode) δ s) ∧
      (∀ s : ℝ, t < s → zeroGapCentre M (L ∘ D.encode) δ s < 0) := by
  have hf := hL.comp D.measurable_encode
  have hp (x) : 0 ≤ (L ∘ D.encode) x := h0 _
  have bf (x) : |(L ∘ D.encode) x| ≤ B := hb _
  have hs' := D.positive_iff_mass hs
  exact ⟨zeroGap_mean_pos M hf hp bf ha ha1 hs', zeroGap_crossing M hf hp bf ha ha1 hs' hδ⟩

include D in
/-- The same crossing expressed using only target integrals. -/
theorem targetCrossing (hz : Measurable z) (hL : Measurable L) (h0 : ∀ y, 0 ≤ L y)
    (hb : ∀ y, |L y| ≤ B) (ha : 0 < a) (ha1 : a ≤ 1)
    (hs : ∀ᵐ y ∂π, 0 < L y ↔ z y < a) (hδ : 0 < δ) :
    0 < (∫ y, L y ∂π) ∧ ∃ t : ℝ, 0 < t ∧ gapCentre π z L δ t = 0 ∧
      (∀ s : ℝ, 0 ≤ s → s < t → 0 < gapCentre π z L δ s) ∧
      (∀ s : ℝ, t < s → gapCentre π z L δ s < 0) := by
  simpa only [D.integral_comp hL, D.gap_eq hz hL] using D.crossing hz hL h0 hb ha ha1 hs hδ

end Lift
end ParticleReview.Menu
