module

public import ParticleTimeFreeFar
public import ParticleTimeFreeSeed

/-! # The cost of a late low deletion with a useful initial seed

At threshold exp(N), the chance of a low deletion with a useful initial
seed absorbs the square of the full geometric cutoff. Only the miss
probability in the other term of `time_free_total` depends on the prior.
-/

@[expose] public section
noncomputable section
open Filter Topology Real NestedSampling
namespace ParticleReview.Shrinking

/-- The second term of the moving-seed estimate still vanishes after
multiplication by the squared cutoff, for any fixed nonnegative costs. -/
theorem time_free_decay (c K : ℝ) (hc : 0 ≤ c) (hK : 0 ≤ K) :
    Tendsto (fun n => (timeMeshBound c K n)^2 *
      (population n * exp (-(exp (population n)) / (2 * population n^2)))) atTop (𝓝 0) := by
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_exp_neg_atTop_nhds_zero.comp hN)
    (Eventually.of_forall fun n => by unfold population; positivity) ?_
  filter_upwards [hN.eventually_ge_atTop 1,
    ((tendsto_exp_div_pow_atTop 4).comp hN).eventually_ge_atTop (4*c + 4*K + 4)] with n hn he
  have hp := zero_lt_one.trans_le hn
  have hs : population n ≤ population n^2 := le_self_pow₀ hn (by decide)
  have hl : log (population n) ≤ population n :=
    (log_le_sub_one_of_pos hp).trans (sub_le_self _ zero_le_one)
  have hd : (2*c + 2*K + 2) * population n^2 ≤ exp (population n) / (2 * population n^2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have h := (le_div_iff₀ (by positivity : 0 < population n^4)).mp he
    linarith only [h]
  unfold timeMeshBound
  apply (log_le_iff_le_exp (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_pow,log_exp,
    log_mul hp.ne' (exp_pos _).ne',log_exp,neg_div,Nat.cast_ofNat]
  linarith only [hd,hs,hl,mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ c * population n),
    mul_le_mul_of_nonneg_left hs hK]

end ParticleReview.Shrinking
