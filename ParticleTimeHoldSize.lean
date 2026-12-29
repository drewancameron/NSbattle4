module

public import Challenge
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Length of a block forcing a strict hit

When every birth stays at the same highest likelihood, the final part
of the block has constant likelihood. One extra unit of population time
beyond the logarithmic threshold makes the weight inequality strict.
-/

@[expose] public section
noncomputable section
open Filter Topology Real NestedSampling
namespace ParticleReview.Shrinking

/-- Number of additional deletions after the cloud reaches agreement. -/
def holdLength (n : ℕ) (δ : ℝ) : ℕ := ⌈population n * (1 + log ((1+δ)/δ))⌉₊

theorem holdLength_spec (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    exp (-(holdLength n δ:ℝ) / population n) < δ/(1+δ) := by
  have hN : 0 < population n := by unfold population; positivity
  have h : 1 + log ((1+δ)/δ) ≤ (holdLength n δ:ℝ) / population n := by
    rw [le_div_iff₀ hN, mul_comm]
    exact Nat.le_ceil _
  rw [neg_div, ← lt_log_iff_exp_lt (by positivity), ← inv_div (1+δ) δ, log_inv]
  exact neg_lt_neg (by linarith only [h])

private theorem hold_population_top : Tendsto population atTop atTop :=
  tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop

/-- The bound allows two populations of replacements and one extra event
in addition to the constant likelihood phase. -/
theorem holdLength_bound {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (hscale : ∀ᶠ n in atTop, log ((1+δ n)/δ n) ≤ sqrt (population n) / 2) :
    ∀ᶠ n in atTop, (((n+2)+(n+2)+holdLength n (δ n)+1 : ℕ):ℝ) ≤ population n ^ (3/2:ℝ) := by
  filter_upwards [hscale, hold_population_top.eventually_ge_atTop 1,
    (tendsto_sqrt_atTop.comp hold_population_top).eventually_ge_atTop 10] with n h hn hs
  have hp := zero_lt_one.trans_le hn
  have hl : 0 ≤ log ((1+δ n)/δ n) :=
    log_nonneg ((one_le_div (hδ n)).mpr (le_add_of_nonneg_left zero_le_one))
  have hu := Nat.ceil_lt_add_one
    (mul_nonneg hp.le (add_nonneg zero_le_one hl))
  have he : population n ^ (3/2:ℝ) = population n * sqrt (population n) := by
    rw [show (3:ℝ)/2 = 1 + 1/2 by norm_num, rpow_add hp, rpow_one, sqrt_eq_rpow]
  simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, he, holdLength]
  change population n + population n + _ + 1 ≤ _
  change 10 ≤ sqrt (population n) at hs
  linarith only [hu,hn,mul_le_mul_of_nonneg_left h hp.le,mul_le_mul_of_nonneg_left hs hp.le]

/-- Every positive finite population mesh limit satisfies the block length condition. -/
theorem mesh_hold_scale {δ : ℕ → ℝ} {ρ : ℝ} (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
    (hρ : Tendsto (fun n => population n*δ n) atTop (𝓝 ρ)) :
    ∀ᶠ n in atTop, log ((1+δ n)/δ n) ≤ sqrt (population n) / 2 := by
  have ht : Tendsto (fun n => log (population n) / sqrt (population n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).tendsto_div_nhds_zero.comp
        hold_population_top
  have hc : Tendsto (fun n => (log (1+2/ρ) + log (population n)) / sqrt (population n))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, add_div, zero_add] using
      ((tendsto_sqrt_atTop.comp hold_population_top).const_div_atTop (log (1+2/ρ))).add ht
  filter_upwards [hρ.eventually (lt_mem_nhds (half_lt_self hr)),
    hold_population_top.eventually_ge_atTop 1,
    hc.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n hn hN hl
  have hp := zero_lt_one.trans_le hN
  have hdn := hδ n
  have h : (1+δ n)/δ n ≤ (1+2/ρ) * population n := by
    have hi : 1/δ n ≤ 2/ρ * population n := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hdn hr]
      linarith only [hn]
    rw [add_div, div_self hdn.ne', add_mul, one_mul]
    linarith only [hi,hN]
  refine (log_le_log (by positivity) h).trans ?_
  rw [log_mul (by positivity) hp.ne']
  linarith only [(div_lt_iff₀ (sqrt_pos_of_pos hp)).mp hl]

end ParticleReview.Shrinking
