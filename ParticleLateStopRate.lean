module

public import ParticleLateStopSource

/-! # Exponents below one half for a quantitative cut estimate

For target error D A^γ choose the auxiliary mass scale A^β with
γ < β < 1/2. The two exceptional probabilities, the localized sources
and the remaining variation term then vanish simultaneously.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {A : ℕ → ℝ} {γ β D : ℝ}

private theorem stop_mesh (ha : Tendsto A atTop (𝓝 0)) (hγ : γ < 1/2) (hD : 0 < D)
    (hs : ∀ᶠ n in atTop, 0 < A n ∧ 2*D ≤ sqrt (population n) * (A n)^(1-γ)) :
    ∀ᶠ n in atTop, 1 / population n ≤ A n := by
  have ht := stop_rpow_zero ha (sub_pos.mpr hγ)
  filter_upwards [hs,ht.eventually_lt_const (mul_pos two_pos hD)] with n hn hu
  have hN : 0 < population n := by unfold population; positivity
  have he : 1 ≤ sqrt (population n) * sqrt (A n) := by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hn.1 (1/2-γ))
    rw [one_mul,mul_assoc,sqrt_eq_rpow (A n),← Real.rpow_add hn.1,
      show (1:ℝ)/2+(1/2-γ) = 1-γ by ring]
    exact hu.le.trans hn.2
  rw [← Real.sqrt_mul hN.le,Real.one_le_sqrt] at he
  exact (div_le_iff₀' hN).mpr he

private theorem stop_exception_rate (ha : Tendsto A atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, 1 / population n ≤ A n) (hβ : β < 1/2) :
    Tendsto (fun n => (A n + 1 / population n) / ((A n)^β)^2 +
      1 / (sqrt (population n) * (A n)^β)) atTop (𝓝 0) := by
  have h1 := (stop_rpow_zero ha (show 0 < 1-β*2 by linarith)).const_mul 2
  have h2 := stop_rpow_zero ha (sub_pos.mpr hβ)
  have hlim := h1.add h2
  rw [mul_zero,zero_add] at hlim
  apply squeeze_zero' _ _ hlim
  · filter_upwards [hp] with n hn
    have hN : 0 < population n := by unfold population; positivity
    have hA : 0 < A n := (by positivity : 0 < 1 / population n).trans_le hn
    positivity
  filter_upwards [hp] with n hn
  have hN : 0 < population n := by unfold population; positivity
  have hA : 0 < A n := (by positivity : 0 < 1 / population n).trans_le hn
  apply add_le_add
  · rw [Real.rpow_sub hA,Real.rpow_one,← Real.rpow_mul_natCast hA.le,← mul_div_assoc]
    push_cast
    exact div_le_div_of_nonneg_right (by linarith only [hn]) (by positivity)
  · rw [Real.rpow_sub hA,← Real.sqrt_eq_rpow,← div_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    simpa only [Real.sqrt_div zero_le_one,Real.sqrt_one] using Real.sqrt_le_sqrt hn

private theorem stop_source_rate (ha : Tendsto A atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, 1 / population n ≤ A n) (h0 : 0 ≤ γ)
    (hγ : γ < 1/2) (hβ : γ < β) (D : ℝ) :
    Tendsto (fun n => (sourcePsi (wordDifferenceRadius M 1 (2*A n)) + sourceRho n +
      (A n)^β) / (D * (A n)^γ)) atTop (𝓝 0) := by
  have hpos : ∀ᶠ n in atTop, 0 < A n := by
    filter_upwards [hp] with n hn
    exact lt_of_lt_of_le (by unfold population; positivity) hn
  have ht := (((stop_sourcePsi M ha hpos hγ).add (stop_sourceRho hp h0 hγ)).add
    (stop_rpow_zero ha (sub_pos.mpr hβ))).div_const D
  rw [zero_add,zero_add,zero_div] at ht
  apply ht.congr'
  filter_upwards [hpos] with n hn
  rw [Real.rpow_sub hn, ← add_div, ← add_div, div_div, mul_comm D]

theorem smallCutRate_of_bound (h0 : 0 ≤ γ) (hγ : γ < 1/2)
    (h : ∃ C b : ℝ, 0 < C ∧ 0 < b ∧ ∀ (n : ℕ) {a η ε : ℝ}, 0 < a → a ≤ η^2 →
      0 < η → η ≤ b → 1 / population n ≤ η^2 → 0 < ε → SmallCutBound M n a ε
        (C * ((a + 1 / population n) / η^2 + 1 / (sqrt (population n) * η) +
          (sourcePsi (wordDifferenceRadius M 1 (2*a)) + sourceRho n + η) / ε))) :
    SmallCutRate M γ := by
  obtain ⟨C,b,_,hb,hc⟩ := h
  intro A ha D η hD hη hs
  obtain ⟨β,hβ,hβ'⟩ := exists_between hγ
  have hp := stop_mesh ha hγ hD hs
  have hlim := ((stop_exception_rate ha hp hβ').add
    (stop_source_rate M ha hp h0 hγ hβ D)).const_mul C
  rw [zero_add,mul_zero] at hlim
  have hu := stop_rpow_zero ha (h0.trans_lt hβ)
  filter_upwards [hp,hs,hlim.eventually_lt_const hη,hu.eventually_lt_const hb,
    ha.eventually_lt_const one_pos] with n hn hsn hle hbn ha'
  have hA := hsn.1
  have hsq : A n ≤ ((A n)^β)^2 := by
    rw [← Real.rpow_mul_natCast hA.le]
    exact (Real.rpow_one _).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_ge hA ha'.le (by push_cast; linarith))
  intro f hf bf hcut
  exact (hc n hA hsq (by positivity) hbn.le (hn.trans hsq) (mul_pos hD
    (Real.rpow_pos_of_pos hA γ)) hf bf hcut).trans hle.le

end ParticleReview.Shrinking
