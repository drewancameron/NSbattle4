module

public import ParticleTimeMomentLowerPath
public import ParticleTimeMomentLowerDrift
import all ParticleTimeMomentLower

/-! # Completed denominator control up to an exponential cutoff

For a prior log tail bounded by `exp (-a * sqrt (log z))`, the population
power of the miss probability still gives a fourth power of decay through
`log z ≤ (a/8)^2 * N^2`.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

private theorem time_hold_seed_cost {n : ℕ} {a K z r : ℝ}
    (ha : 0 < a) (hk : 0 < K) (hz : 1 ≤ z)
    (hu : 2*log K/a ≤ √(log z)) (hub : z ≤ exp ((a/8)^2 * population n^2))
    (hr : 0 ≤ r) (h : r ≤ K * exp (-a * √(log z))) :
    r^(n+2) ≤ 1/z^4 := by
  let u := √(log z)
  have hu0 : 0 ≤ u := sqrt_nonneg _
  have hu2 : u^2 = log z := sq_sqrt (log_nonneg hz)
  have hmax : u ≤ (a/8)*population n := by
    have hz' := Real.log_le_log (zero_lt_one.trans_le hz) hub
    rw [log_exp,← mul_pow,← hu2] at hz'
    exact le_of_sq_le_sq hz' (by unfold population; positivity)
  have hr' : r ≤ exp (-a*u/2) := by
    refine h.trans ?_
    conv_lhs => lhs; rw [← exp_log hk]
    rw [← exp_add,exp_le_exp]
    linarith only [(div_le_iff₀ ha).mp hu,show u = √(log z) from rfl]
  refine (pow_le_pow_left₀ hr hr' (n+2)).trans ?_
  have hn : ((n+2:ℕ) : ℝ) = population n := by simp [population]
  rw [← exp_nat_mul,hn,one_div,← exp_log (zero_lt_one.trans_le hz)]
  rw [← exp_nat_mul,← exp_neg,exp_le_exp,← hu2]
  norm_num
  nlinarith only [mul_le_mul_of_nonneg_right hmax hu0]

/-- It suffices to control the population power of the prior tail,
including the cost of keeping the original seed useful. -/
theorem time_hold_lower_of_miss (R : ℕ → ℝ → Prop)
    (hm : ∀ᶠ n in atTop, ∀ z : ℝ, population n ^ 3 ≤ z → R n z →
      ((2 * 2^M.T) * M.prior.real {x | z ≤ |log (M.likelihood x)|})^(n+2) ≤ 1/z^4) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ z : ℝ, population n ^ 3 ≤ z → R n z →
      (runLaw M.toSamplerData n).real {ω | ∃ k, 3*z ≤
        -log (gridTotal (.gaussian M) M.likelihood n ω k)} ≤ C/z^4 := by
  refine ⟨1 + ((13:ℕ).factorial:ℝ) * 2^13,by positivity,?_⟩
  filter_upwards [hm] with n hn
  intro z hz hR
  have hN : 2 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hN' : 1 ≤ population n := one_le_two.trans hN
  have hp := zero_lt_one.trans_le hN'
  have hz' := (le_self_pow₀ hN' (by decide : 3 ≠ 0)).trans hz
  have hz1 := hN'.trans hz'
  have hz0 := zero_lt_one.trans_le hz1
  obtain ⟨A,hAm,hbad,hA⟩ := time_initial_seed M (exp (-z))
  have hmiss : (runLaw M.toSamplerData n).real {ω | ∀ i, ω.1 i ∉ A} ≤ 1/z^4 := by
    rw [time_seed_miss]
    refine (pow_le_pow_left₀ measureReal_nonneg (hbad.trans
      (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by positivity))) (n+2)).trans (hn z hz hR)
    intro x hx
    have hh := Real.log_le_log (M.likelihood_pos x) (show M.likelihood x ≤ exp (-z) from hx)
    rw [log_exp] at hh
    exact (neg_le_neg hh).trans' (neg_neg z).symm.le |>.trans (neg_le_abs _)
  let j := ⌈z⌉₊
  have hj : (j:ℝ) ≤ population n * z := by
    have h := Nat.ceil_lt_add_one hz0.le
    unfold j
    linarith only [h,hz1,mul_le_mul_of_nonneg_right hN hz0.le]
  rw [add_div]
  refine (measureReal_mono ?_).trans ((measureReal_union_le ..).trans
    (add_le_add hmiss ((time_seed_decay M _ hAm hA n j).trans (time_decay_cost hp hz))))
  rintro ω ⟨k,hk⟩
  by_cases he : ∃ i, ω.1 i ∈ A
  · right
    refine ⟨he,le_of_not_gt fun hg => ?_⟩
    obtain ⟨i,hi⟩ := he
    exact hk.not_gt (time_total_clear (.gaussian M) n j ω hz' hj ⟨i,(hA _ hi).1⟩ hg k)
  · exact Or.inl (not_exists.mp he)

/-- A uniform fourth-power bound for all completed indices, restricted
to the range where an initial miss is sufficiently unlikely. -/
theorem time_hold_lower (hlog : ∃ a : ℝ, 0 < a ∧ ∀ᶠ u : ℝ in atTop,
    M.prior.real {x | exp (u^2) ≤ |log (M.likelihood x)|} ≤ exp (-a*u)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n in atTop, ∀ z : ℝ, population n ^ 3 ≤ z →
      z ≤ exp (c*(population n)^2) →
      (runLaw M.toSamplerData n).real {ω | ∃ k, 3*z ≤
        -log (gridTotal (.gaussian M) M.likelihood n ω k)} ≤ C/z^4 := by
  obtain ⟨a,ha,ht⟩ := hlog
  obtain ⟨u₀,hu₀⟩ := eventually_atTop.1 ht
  let K := (2:ℝ) * 2^M.T
  have hK : 0 < K := by unfold K; positivity
  let R := fun n z => z ≤ exp ((a/8)^2 * population n^2)
  suffices h : ∀ᶠ n in atTop, ∀ z : ℝ, population n ^ 3 ≤ z → R n z →
      (K * M.prior.real {x | z ≤ |log (M.likelihood x)|})^(n+2) ≤ 1/z^4 by
    obtain ⟨C,hC,hl⟩ := time_hold_lower_of_miss M R h
    exact ⟨(a/8)^2,C,by positivity,hC,hl⟩
  have htN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have ht' := Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp htN)
  filter_upwards [ht'.eventually (eventually_ge_atTop (max u₀ (2*log K/a)))] with n hn
  intro z hz hub
  have hN : 2 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hN' : 1 ≤ population n := one_le_two.trans hN
  have hp := zero_lt_one.trans_le hN'
  have hz' := (le_self_pow₀ hN' (by decide : 3 ≠ 0)).trans hz
  have hz1 := hN'.trans hz'
  have hz0 := zero_lt_one.trans_le hz1
  have hu := max_le_iff.mp (hn.trans (sqrt_le_sqrt (Real.log_le_log hp hz')))
  have htail := hu₀ _ hu.1
  rw [sq_sqrt (log_nonneg hz1),exp_log hz0] at htail
  exact time_hold_seed_cost ha hK hz1 hu.2 hub
    (mul_nonneg hK.le measureReal_nonneg) (mul_le_mul_of_nonneg_left htail hK.le)

end ParticleReview.Shrinking
