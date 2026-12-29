module

public import ParticleLateRareCount
public import ParticleHorizonClockLocal

/-! # Current log clock beyond log population

If H−log N diverges, even a fixed multiple of the nominal terminal
mass contains a negligible fraction of the historical record. This
includes the fractional last birth. The current log clock then falls
behind its nominal time by an amount tending to infinity.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {H : ℕ → ℝ}

theorem horizon_atTop (hH : Tendsto (fun n => H n - Real.log (population n)) atTop atTop) :
    Tendsto H atTop atTop := by
  apply tendsto_atTop_mono _ hH
  intro n
  exact sub_le_self _ (Real.log_nonneg (by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]))

theorem horizon_of_log {c : ℝ} (hc : 1 < c)
    (hH : ∀ᶠ n in atTop, c * Real.log (population n) ≤ H n) :
    Tendsto (fun n => H n - Real.log (population n)) atTop atTop := by
  have ht : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  apply tendsto_atTop_mono' _ _ ((Real.tendsto_log_atTop.comp ht).const_mul_atTop
    (sub_pos.mpr hc))
  filter_upwards [hH] with n hn
  simp only [Function.comp_apply]
  linarith

private theorem record_bound {M : Model d} (S : RefreshSchedule M) (n : ℕ)
    (ω : Noise M.toSamplerData n) (t a : ℝ) :
    S.recordAt n ω t (rankMark M a) ≤ S.recordMean n ω (completed n t+1) (rankMark M a) := by
  have hp : 0 ≤ population n := by unfold population; positivity
  rw [S.recordMean_succ]
  simp only [RefreshSchedule.recordAt]
  split
  · exact le_add_of_nonneg_right (div_nonneg (rankMark_nonneg ..) hp)
  · exact add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (rankMark_nonneg ..) (Nat.self_sub_floor_lt_one _).le) hp)

/-- At the terminal time, even a fixed multiple of the nominal
remaining mass contains a vanishing fraction of records. -/
theorem gaussian_horizon_visit (M : Model d)
    (hH : Tendsto (fun n => H n - Real.log (population n)) atTop atTop)
    (A : ℝ) {ε : ℝ} (hε : ε ∈ Ioc (0:ℝ) 1) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      ε ≤ (RefreshSchedule.gaussian M).recordAt n ω (H n) (rankMark M (r (H n - A)))})
      atTop (𝓝 0) := by
  obtain ⟨D,hD,hd⟩ := gaussian_rare_records M
  let u := fun n => H n - Real.log (population n)
  have h1 : Tendsto (fun n => r (u n)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hH
  have h2 : Tendsto (fun n => u n * r (u n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,pow_one,r,u] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hH
  have hl := ((h2.add (h1.const_mul (2 - Real.log ε))).const_mul (Real.exp A)).const_mul D
  simp only [mul_zero,zero_add] at hl
  refine squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_ hl
  filter_upwards [hH.eventually (eventually_ge_atTop 0),
    (horizon_atTop hH).eventually (eventually_ge_atTop (max 0 (1+A)))] with n hn ht
  have hN : 0 < population n := by unfold population; positivity
  have hN1 : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have ht0 := (le_max_left ..).trans ht
  have ha : r (H n - A) ∈ Icc (0:ℝ) (r 1) :=
    ⟨(Real.exp_pos _).le,Real.exp_le_exp.mpr (by linarith [(le_max_right ..).trans ht])⟩
  let k := completed n (H n)+1
  have hk : (k:ℝ) / population n ≤ H n + 1 := by
    rw [div_le_iff₀' hN]
    unfold k
    rw [Nat.cast_succ]
    linarith [show (completed n (H n):ℝ) ≤ population n * H n from
      Nat.floor_le (mul_nonneg hN.le ht0)]
  have hm : max 0 ((k:ℝ) / population n - Real.log (population n * ε)) ≤
      u n + 1 - Real.log ε := by
    rw [Real.log_mul hN.ne' hε.1.ne']
    unfold u
    exact max_le (by linarith [Real.log_nonpos hε.1.le hε.2]) (by linarith)
  have he : population n * r (H n - A) = Real.exp A * r (u n) := by
    rw [r,r,← Real.exp_add,show A + -u n = Real.log (population n) + -(H n-A) by
      unfold u; ring,Real.exp_add,Real.exp_log hN]
  apply le_trans (measureReal_mono ?_) ((hd n k ha hε).trans ?_)
  · intro ω hω
    exact ⟨k,le_rfl,le_trans hω (record_bound _ n ω _ _)⟩
  · rw [he]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl hm) (by unfold r; positivity)) hD).trans_eq (by ring)

/-- The excess H minus the physical clock tends to infinity in probability. -/
theorem gaussian_horizon_clock_lag (M : Model d)
    (hH : Tendsto (fun n => H n - Real.log (population n)) atTop atTop) (A : ℝ) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      H n - physicalClock (.gaussian M) n ω (H n) ≤ A}) atTop (𝓝 0) := by
  let S := RefreshSchedule.gaussian M
  refine squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_
    (gaussian_horizon_visit M hH (A+1) (ε := 1) ⟨one_pos,le_rfl⟩)
  filter_upwards [(horizon_atTop hH).eventually (eventually_ge_atTop 0)] with n hn
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  apply (S.one_le_recordAt_strictCut_iff n ω hn _).mpr
  let q := S.currentMass n ω (completed n (H n))
  change H n - -Real.log q ≤ A at hω
  by_contra! hq
  have hp : 0 < q := (Real.exp_pos _).trans_le hq
  have h := Real.log_le_log (Real.exp_pos _) hq
  rw [Real.log_exp] at h
  change -(H n-(A+1)) ≤ Real.log q at h
  linarith

end ParticleReview.Shrinking
