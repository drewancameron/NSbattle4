module

public import ParticleModerateHitWindow

/-! # The centered record increment to the right of a fixed level

Integrate the predictable drift over a deterministic window of length
A h/√N. Only a fixed-accuracy bound for the unscaled drift is needed.
The interpolation error costs at most four inverse root populations.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real NestedSampling
open scoped Topology
namespace ParticleReview.Moderate
variable {d : ℕ} (M : Model d) {b H s A ε δ : ℝ} {h : ℕ → ℝ}

private theorem record_lower_step (hb : 0 ≤ b) (hs : b ≤ s) (hH : s ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1) (n : ℕ)
    (ω : Noise M.toSamplerData n)
    (hd : ∀ u ∈ Icc 0 H, |recordPredictiveDrift M H n ω u f| ≤ δ) :
    let S := birthNoiseSum M.toSamplerData n f
    let R := sqrt (population n)
    centeredRecord M n ω b f - centeredRecord M n ω s f ≤
      (S (completed n b) ω - S (completed n s) ω) / R + 4 / R + δ * (s-b) := by
  intro S R
  have ht : s ∈ Icc 0 H := ⟨hb.trans hs,hH⟩
  have hu : b ∈ Icc 0 H := ⟨hb,hs.trans hH⟩
  let F := fun u => recordPredictiveDrift M H n ω u f
  have hi : |(∫ u in 0..s, F u) - ∫ u in 0..b, F u| ≤ δ * (s-b) := by
    rw [intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_recordPredictiveDrift M n ω ht hf bf)
      (intervalIntegrable_recordPredictiveDrift M n ω hu hf bf),← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := δ) ?_).trans_eq
      (by rw [abs_of_nonneg (sub_nonneg.mpr hs)])
    intro u hu'
    rw [uIoc_of_le hs] at hu'
    exact hd u ⟨hb.trans hu'.1.le,hu'.2.trans hH⟩
  have hn := (abs_le.mp (abs_scaled_birthNoiseAt_sub_completed_le M.toSamplerData n ω hb bf)).2
  have hm := (abs_le.mp (abs_scaled_birthNoiseAt_sub_completed_le M.toSamplerData n ω ht.1 bf)).1
  unfold F at hi
  rw [centeredRecord_eq_initial_add_noise_add_drift M hu n ω hf bf,
    centeredRecord_eq_initial_add_noise_add_drift M ht n ω hf bf]
  unfold S R
  rw [sub_div,show 4 / sqrt (population n) =
    2*1 / sqrt (population n) + 2*1 / sqrt (population n) by ring]
  linarith only [hn,hm,(abs_le.mp hi).1]

/-- The one-sided statement suffices for inversion. It holds for any
fixed unit-bounded Borel mark with the given coarse drift control. -/
theorem record_right_lower_tail (hh : Scale h) (hb : 0 ≤ b) (hH : b < H)
    (hA : 0 < A) {f : Point d → ℝ} (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1)
    (hc : ∀ δ : ℝ, 0 < δ → Negligible (runLaw M.toSamplerData) h (fun n => {ω |
      ∃ t ∈ Icc 0 H, δ * sqrt (population n) ≤ |recordPredictiveDrift M H n ω t f|}))
    (hε : 0 < ε) : Negligible (runLaw M.toSamplerData) h (fun n => {ω |
      ε * h n ≤ centeredRecord M n ω b f - centeredRecord M n ω (hitRight b A h n) f}) := by
  let a := ε / (4*A)
  have ha : 0 < a := by unfold a; positivity
  refine ((hc a ha).union hh
    (birth_short_lower_tail _ hh hb hA hf bf (half_pos hε))).mono ?_
  filter_upwards [hitRight_window hh hb hH hA,hh.grow.eventually (eventually_ge_atTop (16/ε))]
    with n hn hlarge
  intro ω hω
  apply or_iff_not_imp_left.mpr
  intro hgood
  let R := sqrt (population n)
  let s := hitRight b A h n
  let S := birthNoiseSum M.toSamplerData n f
  have hr : 1 ≤ R := one_le_sqrt.mpr
    (by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n])
  have hp := zero_lt_one.trans_le hr
  have hd : ∀ u ∈ Icc 0 H, |recordPredictiveDrift M H n ω u f| ≤ a * R :=
    fun u hu => le_of_not_ge fun h => hgood ⟨u,hu,h⟩
  have hz := le_trans hω (record_lower_step M hb hn.1 hn.2.1 hf bf n ω hd)
  have he : a * R * (s-b) = ε * h n / 4 := by
    rw [mul_assoc,hitRight_scale]
    unfold a
    field_simp
  have he' : 4 / R ≤ ε * h n / 4 :=
    (div_le_self (by norm_num : (0:ℝ) ≤ 4) hr).trans
      (by linarith only [(div_le_iff₀' hε).mp hlarge])
  change ε * h n ≤ (S (completed n b) ω - S (completed n s) ω) / R + 4/R + a*R*(s-b) at hz
  change ε/2 * R * h n ≤ S (completed n b) ω - S (completed n s) ω
  rw [mul_right_comm,← le_div_iff₀ hp]
  linarith only [hz,he,he']

end ParticleReview.Moderate
