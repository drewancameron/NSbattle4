module

public import ParticleBandMomentTransfer

/-! # Quadratic agreement and products on the same row -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace ParticleReview.Shrinking
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {X Y : ∀ n, Ω n → ℝ}

/-- An eventual cubic probability tail for each coordinate suffices for
agreement in quadratic mean, given agreement in probability. -/
theorem band_second_sub_zero (hmx : ∀ n, Measurable (X n)) (hmy : ∀ n, Measurable (Y n))
    (hbx : ∀ n, ∃ B : ℝ, ∀ ω, |X n ω| ≤ B) (hby : ∀ n, ∃ B : ℝ, ∀ ω, |Y n ω| ≤ B)
    {C D : ℝ}
    (htx : ∀ᶠ n in atTop, ∀ y : ℝ, 1 ≤ y → (P n).real {ω | y ≤ |X n ω|} ≤ C / y ^ 3)
    (hty : ∀ᶠ n in atTop, ∀ y : ℝ, 1 ≤ y → (P n).real {ω | y ≤ |Y n ω|} ≤ D / y ^ 3)
    (hdiff : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => (P n).real {ω | ε ≤ |X n ω - Y n ω|}) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, (X n ω - Y n ω)^2 ∂P n) atTop (𝓝 0) := by
  refine band_second_zero (X := fun n ω => X n ω - Y n ω) (fun n => (hmx n).sub (hmy n))
    hdiff ?_ (C := max 8 (8 * (C + D))) ?_
  · intro n
    obtain ⟨B,hB⟩ := hbx n
    obtain ⟨A,hA⟩ := hby n
    exact ⟨B + A,fun ω => (abs_sub _ _).trans (add_le_add (hB ω) (hA ω))⟩
  filter_upwards [htx,hty] with n hn hn'
  intro y hy
  have hp : 0 < y := zero_lt_one.trans_le hy
  by_cases hu : 1 ≤ y/2
  · refine (measureReal_mono ?_).trans ((measureReal_union_le ..).trans
      ((add_le_add (hn _ hu) (hn' _ hu)).trans ?_))
    · intro ω hω
      by_contra h
      have h₁ : |X n ω| < y/2 := lt_of_not_ge fun ht => h (.inl ht)
      have h₂ : |Y n ω| < y/2 := lt_of_not_ge fun ht => h (.inr ht)
      exact hω.not_gt ((abs_sub _ _).trans_lt ((add_lt_add h₁ h₂).trans_eq (add_halves y)))
    · refine le_trans ?_ (div_le_div_of_nonneg_right (le_max_right ..) (by positivity))
      exact le_of_eq (by field_simp; ring)
  · refine measureReal_le_one.trans ((one_le_div (by positivity)).mpr
      (le_trans ?_ (le_max_left ..)))
    exact (pow_le_pow_left₀ hp.le (by linarith : y ≤ 2) 3).trans_eq (by norm_num)

/-- Polarization on each row identifies the mixed second moment. -/
theorem band_product_limit (hmx : ∀ n, Measurable (X n)) (hmy : ∀ n, Measurable (Y n))
    (hbx : ∀ n, ∃ B : ℝ, ∀ ω, |X n ω| ≤ B) (hby : ∀ n, ∃ B : ℝ, ∀ ω, |Y n ω| ≤ B)
    {v : ℝ} (hxx : Tendsto (fun n => ∫ ω, X n ω ^ 2 ∂P n) atTop (𝓝 v))
    (hyy : Tendsto (fun n => ∫ ω, Y n ω ^ 2 ∂P n) atTop (𝓝 v))
    (hsub : Tendsto (fun n => ∫ ω, (X n ω - Y n ω)^2 ∂P n) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, X n ω * Y n ω ∂P n) atTop (𝓝 v) := by
  have h := ((hxx.add hyy).sub hsub).div_const 2
  rw [show (v + v - 0) / 2 = v by ring] at h
  refine h.congr fun n => ?_
  obtain ⟨B,hB⟩ := hbx n
  obtain ⟨A,hA⟩ := hby n
  have hi : MemLp (X n) 2 (P n) :=
    .of_bound (hmx n).aestronglyMeasurable B (ae_of_all _ hB)
  have hj : MemLp (Y n) 2 (P n) :=
    .of_bound (hmy n).aestronglyMeasurable A (ae_of_all _ hA)
  erw [← integral_add hi.integrable_sq hj.integrable_sq,
    ← integral_sub (hi.integrable_sq.add hj.integrable_sq) (hi.sub hj).integrable_sq,
    ← integral_div]
  exact integral_congr_ae (ae_of_all _ fun ω => by simp only [Pi.add_apply,Pi.sub_apply]; ring)

end ParticleReview.Shrinking
