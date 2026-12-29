module

public import ParticleTimeEnergyGrowth

/-! # Volume control from a coercivity bound

A power bound on distance in terms of the energy puts all the required
sublevels in expanding balls, even if the low sublevels lack regularity.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Filter NestedSampling
namespace ParticleReview.Shrinking

/-- The same coercivity used to obtain short exits from high convex
shells also gives the required volume growth, without convexity. -/
theorem time_energy_coercive {d : ℕ} {E : Point d → ℝ} (z : Point d) {A β : ℝ}
    (hA : 0 < A) (hb : 0 < β) (hβ : β < 1)
    (hg : ∀ y : Point d, ‖y-z‖ ≤ A * (max 1 (E y))^β) :
    ∀ B : ℝ, 0 < B → ∃ F : ℝ, 0 < F ∧ ∀ᶠ n in atTop,
      volume {y | E y ≤ 3 * exp (B * population n)} ≠ ⊤ ∧
      volume.real {y | E y ≤ 3 * exp (B * population n)} ≤ exp (F * population n) := by
  intro B hB
  have ha : 0 < (3*A^2)⁻¹ := by positivity
  obtain ⟨F,hF,h⟩ := time_energy_growth ha z (2*B) (by positivity)
  refine ⟨F,hF,?_⟩
  filter_upwards [h] with n hn
  have hN : 0 < population n := by unfold population; positivity
  have he : 1 ≤ 3 * exp (B * population n) :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_exp (by positivity))
  have hsub : {y | E y ≤ 3 * exp (B * population n)} ⊆
      {y | (3*A^2)⁻¹ * ‖y-z‖^2 ≤ 3 * exp (2*B * population n)} := by
    intro y hy
    have hu := (rpow_le_rpow (zero_le_one.trans (le_max_left 1 (E y)))
      (max_le he hy) hb.le).trans (rpow_le_self_of_one_le he hβ.le)
    have hr := (hg y).trans (mul_le_mul_of_nonneg_left hu hA.le)
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hr 2) ha.le).trans_eq ?_
    rw [inv_mul_eq_div,div_eq_iff (by positivity : (3*A^2:ℝ) ≠ 0),
      mul_assoc (2:ℝ) B, two_mul, exp_add]
    ring
  exact ⟨measure_ne_top_of_subset hsub hn.1,(measureReal_mono hsub hn.1).trans hn.2⟩

end ParticleReview.Shrinking
