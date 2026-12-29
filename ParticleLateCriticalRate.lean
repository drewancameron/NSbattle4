module

public import ParticleLateCriticalEstimate
public import ParticleLateStopControl

/-! # An explicit small-cut bound on the original Gaussian row -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ}

/-- Maximum over all event indices, for each deterministic unit mark on
the strict cut. The threshold ε is on the root-population scale. -/
theorem gaussian_small_cut_bound (M : Model d) :
    ∃ C b : ℝ, 0 < C ∧ 0 < b ∧ ∀ (n : ℕ) {a η ε : ℝ}, 0 < a → a ≤ η^2 → 0 < η →
      η ≤ b → 1 / population n ≤ η^2 → 0 < ε →
      SmallCutBound M n a ε (C * ((a + 1 / population n) / η^2 +
        1 / (Real.sqrt (population n) * η) +
        (sourcePsi (wordDifferenceRadius M 1 (2*a)) + sourceRho n + η) / ε)) := by
  obtain ⟨C,b,hC,hb,h⟩ := gaussian_small_cut_estimate M
  refine ⟨C,b,hC,hb,?_⟩
  intro n a η ε ha haη hη hηb hn hε f hf bf hs
  obtain ⟨E,hE,he⟩ := h n ha haη hη hηb hn
  obtain ⟨U,hu,hb',hle⟩ := he hf bf hs
  let μ := runLaw M.toSamplerData n
  have hi := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := fun ω => ‖U ω‖)
    (ae_of_all _ fun _ => norm_nonneg _) (hu.integrable (by norm_num)).norm ε
  rw [mul_add C _ (_ / ε),← mul_div_assoc]
  refine le_trans (measureReal_mono (s₂ := Eᶜ ∪ {ω | ε ≤ ‖U ω‖}) ?_)
    ((measureReal_union_le ..).trans (add_le_add hE
      ((le_div_iff₀' hε).mpr (hi.trans ((late_integral_norm_le hu).trans hb')))))
  rintro ω ⟨k,hk⟩
  by_cases hω : ω ∈ E
  · exact Or.inr (hk.trans ((hle ω hω k).trans (le_abs_self _)))
  · exact Or.inl hω

end ParticleReview.Shrinking
