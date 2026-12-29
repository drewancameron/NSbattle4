module

public import ParticleTimeFreeFar

/-! # One finite prior moment for the cost of missing every seed

At threshold exp(N), the squared cutoff exp(2c N log N + 2K N) contributes
a factor N^(2c) and the constant exp(2K) to each of N identical factors. A single moment of
order 2c suffices by dominated convergence on the shrinking tail.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {c p : ℝ}

/-- Taking the population power absorbs the full squared cutoff,
including the linear term in its exponent. -/
theorem timeMeshBound_mul_pow (B : ℝ) {r : ℕ → ℝ} (hr : ∀ n, 0 ≤ r n)
    (ht : Tendsto (fun n => (population n)^(2*c) * r n) atTop (𝓝 0)) :
    Tendsto (fun n => timeMeshBound c B n ^ 2 * (r n)^(n+2)) atTop (𝓝 0) := by
  have hk := ht.const_mul (exp (2*B))
  rw [mul_zero] at hk
  have hu := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp
    (tendsto_add_atTop_nat 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun n => mul_nonneg (sq_nonneg _) (pow_nonneg (hr n) _)) ?_
  filter_upwards [hk.eventually_le_const (by norm_num : (0:ℝ) < 1/2)] with n hn
  have hp : 0 < population n := by unfold population; positivity
  have he : timeMeshBound c B n ^ 2 =
      (exp (2*B) * (population n)^(2*c))^(n+2) := by
    rw [timeMeshBound,Real.rpow_def_of_pos hp,← exp_add,← exp_nat_mul,← exp_nat_mul]
    congr 1
    simp only [Nat.cast_add,Nat.cast_ofNat,population]
    ring
  rw [he,← mul_pow,mul_assoc]
  exact pow_le_pow_left₀ (mul_nonneg (exp_pos _).le
    (mul_nonneg (rpow_nonneg hp.le _) (hr n))) hn (n+2)

/-- The prior tail at exp(N) pays the squared cutoff after taking the
population power. No moment hypothesis is needed for this implication. -/
theorem time_free_power_of_tail (B : ℝ)
    (ht : Tendsto (fun n => (population n)^(2*c) *
      M.prior.real {x | exp (population n) ≤ |log (M.likelihood x)|}) atTop (𝓝 0)) :
    Tendsto (fun n => timeMeshBound c B n ^ 2 *
      (((2 * 2^M.T) * M.prior.real {x | exp (population n) ≤ |log (M.likelihood x)|})^(n+2)))
        atTop (𝓝 0) := by
  apply timeMeshBound_mul_pow B (fun _ => by positivity)
  simpa only [mul_zero,mul_left_comm] using ht.const_mul ((2:ℝ)*2^M.T)

/-- A single moment of the logarithm of a nonnegative observable
controls its prior tail at exp(N), including the endpoint p = 2c. -/
theorem time_prior_tail_of_log {g : Point d → ℝ} (hg : Measurable g) (hn : ∀ x, 0 ≤ g x)
    (hc : 0 < c) (hp : 2*c ≤ p)
    (hi : Integrable (fun x => (log (1+g x)) ^ p) M.prior) :
    Tendsto (fun n => (population n)^(2*c) *
      M.prior.real {x | exp (population n) ≤ g x}) atTop (𝓝 0) := by
  let A (n : ℕ) := {x | exp (population n) ≤ g x}
  let f (x : Point d) := (log (1+g x)) ^ p
  let F n := (A n).indicator (fun _ => (population n)^(2*c))
  have hm n : MeasurableSet (A n) := measurableSet_le measurable_const
    hg
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hl (x) : Tendsto (fun n => F n x) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [(tendsto_exp_atTop.comp hN).eventually_gt_atTop
      (g x)] with n hn
    exact (indicator_of_notMem (show x ∉ A n from hn.not_ge) _).symm
  have hb (n x) : ‖F n x‖ ≤ f x := by
    have h : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
    have h' := zero_lt_one.trans_le h
    unfold F
    by_cases hx : x ∈ A n
    · rw [indicator_of_mem hx,Real.norm_of_nonneg (by positivity)]
      have hu := Real.log_le_log (exp_pos _) (show exp (population n) ≤
        1+g x from hx.trans (le_add_of_nonneg_left zero_le_one))
      rw [log_exp] at hu
      exact (rpow_le_rpow_of_exponent_le h hp).trans
        (rpow_le_rpow h'.le hu ((by positivity : 0 ≤ 2*c).trans hp))
    rw [indicator_of_notMem hx,norm_zero]
    exact rpow_nonneg (log_nonneg (le_add_of_nonneg_right (hn x))) _
  have ht := tendsto_integral_filter_of_dominated_convergence (μ := M.prior)
    (l := atTop) (F := F) (f := fun _ => 0) f
    (.of_forall fun n => (measurable_const.indicator (hm n)).aestronglyMeasurable)
    (.of_forall fun n => ae_of_all _ (hb n)) hi (ae_of_all _ hl)
  rw [integral_zero] at ht
  apply ht.congr'
  filter_upwards with n
  unfold F
  rw [integral_indicator_const _ (hm n),smul_eq_mul,mul_comm]

/-- At the endpoint p = 2c the rescaled indicator still tends to zero
pointwise and is dominated by the integrable prior moment. -/
theorem time_free_prior_power (hc : 0 < c) (hp : 2*c ≤ p)
    (hi : Integrable (fun x => (log (1+|log (M.likelihood x)|)) ^ p) M.prior) :
    Tendsto (fun n => (population n)^(2*c) *
      M.prior.real {x | exp (population n) ≤ |log (M.likelihood x)|}) atTop (𝓝 0) :=
  time_prior_tail_of_log M
    (continuous_abs.measurable.comp M.toSamplerData.likelihood_measurable.log)
    (fun _ => abs_nonneg _) hc hp hi

end ParticleReview.Shrinking
