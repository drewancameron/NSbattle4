module

public import ParticleModerateScale
public import ParticleModerateHitNoise
public import ParticleModerateHitIdentity

/-! # One-sided innovation cost over a short deterministic window

A block of order √N h events has an exponentially small chance of a
downward innovation of order √N h. This costs more than the speed h²
at every moderate scale. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real NestedSampling
open scoped Topology
namespace ParticleReview.Moderate
variable {d : ℕ} {b H A ε : ℝ} {h : ℕ → ℝ}

def hitRight (b A : ℝ) (h : ℕ → ℝ) (n : ℕ) :=
  b + A * (h n / sqrt (population n))

theorem hitRight_scale (b A : ℝ) (h : ℕ → ℝ) (n : ℕ) :
    sqrt (population n) * (hitRight b A h n - b) = A * h n := by
  have hp : 0 < population n := by unfold population; positivity
  rw [hitRight,add_sub_cancel_left,mul_left_comm,mul_div_cancel₀ _ (sqrt_pos.mpr hp).ne']

theorem hitRight_window (hh : Scale h) (hb : 0 ≤ b) (hH : b < H) (hA : 0 < A) :
    ∀ᶠ n in atTop, b ≤ hitRight b A h n ∧ hitRight b A h n ≤ H ∧
      completed n (hitRight b A h n) < completed n H := by
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n => hitRight b A h n + 1 / population n) atTop (𝓝 b) := by
    simpa only [mul_zero,add_zero] using! ((hh.small.const_mul A).const_add b).add
      (hN.const_div_atTop 1)
  filter_upwards [hh.pos,ht.eventually_lt_const hH] with n hn hu
  let s := hitRight b A h n
  have hp : 0 < population n := by unfold population; positivity
  have hs : b ≤ s := le_add_of_nonneg_right (by positivity)
  refine ⟨hs,(le_add_of_nonneg_right (by positivity)).trans hu.le,?_⟩
  apply Nat.le_floor
  have hi : (completed n s : ℝ) ≤ population n * s :=
    Nat.floor_le (mul_nonneg hp.le (hb.trans hs))
  have hh' := mul_lt_mul_of_pos_left hu hp
  rw [mul_add,mul_div_cancel₀ _ hp.ne'] at hh'
  push_cast
  exact (add_le_add_left hi _).trans hh'.le

private theorem block_width (hb : 0 ≤ b) (hA : 0 < A) (n : ℕ) (hn : 1 ≤ h n) :
    (completed n (hitRight b A h n) : ℝ) - completed n b ≤
      (A+1) * sqrt (population n) * h n := by
  let R := sqrt (population n)
  let s := hitRight b A h n
  have hp : 0 < population n := by unfold population; positivity
  have hr : 1 ≤ R := one_le_sqrt.mpr
    (by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n])
  have hs : b ≤ s := le_add_of_nonneg_right (by have := zero_lt_one.trans_le hn; positivity)
  have he : population n * (s-b) = R * (A * h n) := by
    rw [← hitRight_scale b A h n,← mul_assoc,show R * sqrt (population n) = population n from
      Real.mul_self_sqrt hp.le]
  have hf : (completed n s : ℝ) ≤ population n * s :=
    Nat.floor_le (mul_nonneg hp.le (hb.trans hs))
  have hu : population n * b < (completed n b : ℝ) + 1 := Nat.lt_floor_add_one _
  change (completed n s : ℝ) - completed n b ≤ (A+1) * R * h n
  linarith only [hf,hu,he,one_le_mul_of_one_le_of_one_le hr hn]

theorem birth_short_lower_tail (D : SamplerData d) (hh : Scale h) (hb : 0 ≤ b)
    (hA : 0 < A) {f : Point d → ℝ} (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1)
    (hε : 0 < ε) : Negligible (runLaw D) h (fun n => {ω |
      ε * sqrt (population n) * h n ≤ birthNoiseSum D n f (completed n b) ω -
        birthNoiseSum D n f (completed n (hitRight b A h n)) ω}) := by
  let θ := min (1/4) (ε / (8*(A+1)))
  have hp : 0 < θ := by unfold θ; positivity
  have hθ : θ ≤ 1/4 := min_le_left ..
  have he : θ * (8*(A+1)) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  intro L hL
  filter_upwards [hh.grow.eventually (eventually_ge_atTop 1),
    hh.small.eventually_lt_const (show 0 < θ*ε/(2*L) by positivity)] with n hn ht
  have hn' := zero_lt_one.trans_le hn
  have hr : 0 < sqrt (population n) := by unfold population; positivity
  have hs : b ≤ hitRight b A h n := le_add_of_nonneg_right (by positivity)
  have hk : completed n b ≤ completed n (hitRight b A h n) :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left hs (by unfold population; positivity))
  refine (birth_block_tail D n hk hf bf hp.le hθ _).trans (exp_le_exp.mpr ?_)
  have hc := mul_le_mul_of_nonneg_left (block_width hb hA n hn)
    (show 0 ≤ 4*θ^2 by positivity)
  have hu := mul_le_mul_of_nonneg_right he (show 0 ≤ θ * sqrt (population n) * h n by positivity)
  have hv := mul_le_mul_of_nonneg_right
    ((div_lt_div_iff₀ hr (by positivity : 0 < 2*L)).mp ht).le hn'.le
  linarith only [hc,hu,hv]

end ParticleReview.Moderate
