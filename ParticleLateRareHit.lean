module

public import ParticleLateRareMiss
public import ParticleLateRareMinor

/-! # First visit before the shrinking-tolerance stop

At time two the current mass is below exp(−1) except on a set with
arbitrarily high polynomial decay. The first strict hit is always
later than half the logarithmic tolerance time for small tolerances.
A compact proposal lower bound then applies on each remaining event
until the first visit. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling Real
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

private theorem rare_time_window (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (hd : δ < r 12) :
    let L := log (1 / δ)
    let j := completed n 2
    let k := completed n (L/2)
    j ≤ k ∧ population n * L / 4 ≤ (k:ℝ)-j ∧
      ∀ ω, k ≤ stopIndex M.toSamplerData n ω δ := by
  intro L j k
  have hL : 12 < L := by
    have h := Real.log_lt_log hδ hd
    rw [r,log_exp] at h
    unfold L
    rw [one_div,log_inv]
    linarith
  have hn : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp := zero_lt_one.trans_le hn
  refine ⟨Nat.floor_mono (mul_le_mul_of_nonneg_left (by linarith : 2 ≤ L/2) hp.le),?_,?_⟩
  · have hj : (j:ℝ) ≤ population n * 2 := Nat.floor_le (by positivity)
    have hk : population n * (L/2) < (k:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [hj,hk,mul_lt_mul_of_pos_left hL hp,hn]
  · have hu : δ < r (L/2) := by
      rw [r,← Real.log_lt_iff_lt_exp hδ]
      unfold L at *
      rw [one_div,log_inv] at hL ⊢
      linarith
    intro ω
    have hl := (completed_lt_index (.gaussian M) hδ (by linarith : 0 ≤ L/2) hu n ω).le
    simpa only [index,PositivePayoff.likelihood_index,RefreshSchedule.gaussian_stopIndex] using hl

theorem gaussian_rare_hit_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ p : ℕ, 0 < p → ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) {a δ : ℝ},
      0 < a → 0 < δ → δ < r 12 →
      (runLaw M.toSamplerData n).real {ω | ∀ l ≤ stopIndex M.toSamplerData n ω δ,
        ∀ i, a ≤ M.mass (live M.toSamplerData n ω l i)} ≤
        C / Real.sqrt (population n)^p + exp (-(c * (population n * a * log (1 / δ)))) := by
  let S := RefreshSchedule.gaussian M
  obtain ⟨c,hc,h⟩ := gaussian_rank_minor M
  refine ⟨c/4,by positivity,fun p hp => ?_⟩
  obtain ⟨C,hC,hb⟩ := hit_failure_bound S (RefreshSchedule.gaussian_reversible M)
    zero_le_one (by norm_num : (1:ℝ) < 2) p hp
  refine ⟨C,hC,?_⟩
  intro n a δ ha hδ hd
  obtain ⟨hjk,hk,hs⟩ := rare_time_window M n hδ hd
  have hu := rankMiss_bound (M := M) (a := a) (b := c*a) (fun {q} hq hq' => h ha hq hq') n hjk
  refine (measureReal_mono ?_).trans ((measureReal_union_le ..).trans
    (add_le_add (hb n) (hu.trans (exp_le_exp.mpr ?_))))
  · intro ω hw
    rcases le_or_gt (r 1) (S.currentMass n ω (completed n 2)) with hx|hx
    · exact Or.inl hx
    · refine Or.inr ⟨hx,fun l hl i => ?_⟩
      rw [RefreshSchedule.gaussian_live]
      exact hw l (hl.trans (hs ω)) i
  · linarith only [mul_le_mul_of_nonneg_left hk (mul_nonneg hc.le ha.le)]

theorem gaussian_rare_hit {a δ : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hδ : ∀ n, 0 < δ n)
    (hd : Tendsto δ atTop (𝓝 0))
    (ht : Tendsto (fun n => population n * a n * log (1 / δ n)) atTop atTop) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      ∀ l ≤ stopIndex M.toSamplerData n ω (δ n),
        ∀ i, a n ≤ M.mass (live M.toSamplerData n ω l i)}) atTop (𝓝 0) := by
  obtain ⟨c,hc,h⟩ := gaussian_rare_hit_bound M
  obtain ⟨C,_,hu⟩ := h 1 one_pos
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hh := ((Real.tendsto_sqrt_atTop.comp hN).const_div_atTop C).add
    (tendsto_exp_neg_atTop_nhds_zero.comp (ht.const_mul_atTop hc))
  rw [add_zero] at hh
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ hh
  filter_upwards [hd.eventually_lt_const (show 0 < r 12 from exp_pos _)] with n hn
  simpa only [Function.comp_apply,pow_one] using hu n (ha n) (hδ n) hn

end ParticleReview.Shrinking
