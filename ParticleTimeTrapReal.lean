module

public import ParticleTimeTrapVariance
public import ParticleTimeHoldLaw

/-! # Absolute time errors of any positive real order

All integer moments on a fixed row suffice to pass from extended
risk bounds to statements about ordinary real expectations.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

theorem time_trap_real_moment {δ : ℕ → ℝ}
    (hδ : ∀ n, 0 < δ n) {q : ℝ} (hq : 0 < q)
    (h : Tendsto (fun n => ⨅ a : ℝ,
      ∫⁻ ω, ENNReal.ofReal (|firstHitTime M (δ n) n ω - a| ^ q) ∂runLaw M.toSamplerData n)
      atTop (𝓝 ⊤)) (a : ℕ → ℝ) :
    Tendsto (fun n => ∫ ω, |firstHitTime M (δ n) n ω - a n| ^ q ∂runLaw M.toSamplerData n)
      atTop atTop := by
  apply ENNReal.tendsto_ofReal_nhds_top.mp
  refine tendsto_nhds_top_mono' h fun n => ?_
  rw [ofReal_integral_eq_lintegral_ofReal (firstHitTime_abs_integrable M (hδ n) n (a n) hq)
    (ae_of_all _ fun _ => rpow_nonneg (abs_nonneg _) _)]
  exact iInf_le _ (a n)

end ParticleReview.Shrinking
