module

public import ParticleBandBase
public import ParticleModerateEndpoint
import all ParticleLateStopGap

/-! # Negligible weight error on the width of the crossing band

The logarithmic error at the first strict hit has a tight weighted
scale. Returning to assigned mass gains a factor of the tolerance
raised to the smaller of one half and the peak exponent. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Real Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ}

private theorem band_weight_error (n : ℕ) (ω : Noise M.toSamplerData n) {p a s : ℝ}
    (hp : p ≤ 1/2) (ha : 0 < a) (hr : r s ≤ 2*a) (hsmall : |s - firstHitTime M a n ω| ≤ 1) :
    |remainingWeight n (stopIndex M.toSamplerData n ω a) - r s| ≤
      2 * sqrt 2 * a^p * ((max a (1 / population n))^(1/2-p) * sqrt (population n) *
        |s - firstHitTime M a n ω|) * bandWidth n s := by
  let Δ := s - firstHitTime M a n ω
  have hu : remainingWeight n (stopIndex M.toSamplerData n ω a) = r s * exp Δ := by
    unfold Δ firstHitTime remainingWeight r population
    rw [← exp_add]
    congr 1
    ring
  have hN : 0 < population n := by unfold population; positivity
  have hr' : 0 < r s := exp_pos _
  have hw : sqrt (population n) * bandWidth n s = sqrt (r s) := by
    rw [bandWidth,← Real.sqrt_mul hN.le,mul_div_cancel₀ _ hN.ne']
  have hroot : sqrt (r s) ≤ sqrt 2 * a^p * (max a (1 / population n))^(1/2-p) := by
    refine (Real.sqrt_le_sqrt hr).trans ?_
    rw [Real.sqrt_mul zero_le_two,Real.sqrt_eq_rpow a,
      show (1/2:ℝ) = p + (1/2-p) by ring,Real.rpow_add ha,
      show p + (1/2-p) - p = 1/2-p by ring,← mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ha.le (le_max_left ..) (sub_nonneg.mpr hp)) (by positivity)
  rw [hu,← mul_sub_one,abs_mul,abs_of_pos hr']
  calc
    _ ≤ r s * (2 * |Δ|) := mul_le_mul_of_nonneg_left (Real.abs_exp_sub_one_le hsmall) hr'.le
    _ = sqrt (r s) * (2 * |Δ| * (sqrt (population n) * bandWidth n s)) := by
      rw [hw,mul_left_comm (sqrt (r s)),Real.mul_self_sqrt hr'.le,mul_comm]
    _ ≤ _ := by
      have hb := (bandWidth_pos n s).le
      refine (mul_le_mul_of_nonneg_right hroot (by positivity)).trans_eq ?_
      unfold Δ
      ring

/-- All positive shrinking tolerances are allowed, with the exact
deterministic crossing and post-replacement weight at the strict hit. -/
theorem band_weight_all (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      ε * bandWidth n (t n) ≤ |remainingWeight n (stopIndex M.toSamplerData n ω (δ n)) -
        r (t n)|}) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun b hb => Eventually.of_forall fun _ => hb.trans_le measureReal_nonneg,?_⟩
  intro η hη
  let p := min (1/2) (peakExponent M)
  have hp : 0 < p := lt_min (by norm_num) (peakExponent_pos M)
  have hp' : p ≤ 1/2 := min_le_left ..
  obtain ⟨B,hB,h⟩ := shrinking_time_endpoint_weighted M hδ hd ht (half_pos hη)
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hu := ((stop_rpow_zero hd hp).const_mul (2 * sqrt 2)).mul_const B
  rw [mul_zero,zero_mul] at hu
  filter_upwards [h,hu.eventually_lt_const he,crossing_le_twice M hδ hd ht,
    ((tendsto_rpow_atTop hp).comp hN).eventually_ge_atTop B] with n hn hsmall hr hlarge
  refine (measureReal_mono ?_).trans_lt (hn.trans_lt (half_lt_self hη))
  intro ω hω
  let S := (max (δ n) (1 / population n))^(1/2-p) * sqrt (population n)
  have hS : B ≤ S := le_trans hlarge (endpoint_floor n (δ n) hp')
  have ha := hδ n
  have hr' := hr.trans (mul_le_mul_of_nonneg_left (div_le_self ha.le
    (le_add_of_nonneg_right ha.le)) zero_le_two)
  have hw := bandWidth_pos n (t n)
  by_contra hbad
  have hb : S * |t n - firstHitTime M (δ n) n ω| < B := lt_of_not_ge hbad
  have htime := (mul_lt_mul_iff_right₀ (hB.trans_le hS)).mp
    (show S * |t n - firstHitTime M (δ n) n ω| < S * 1 by rw [mul_one]; exact hb.trans_le hS)
  exact (band_weight_error M n ω hp' ha hr' htime.le).trans_lt
    (mul_lt_mul_of_pos_right ((mul_le_mul_of_nonneg_left hb.le (by positivity)).trans_lt hsmall)
      hw) |>.not_ge hω

end ParticleReview.Shrinking
