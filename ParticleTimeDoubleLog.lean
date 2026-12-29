module

public import ParticleTimeHoldLower
public import ParticleTimeMomentLog

/-! # Logarithm tails through any fixed multiple of N log N in the exponent

Raise the cost of an initial miss to the population power. At a
threshold z, the available exponent is proportional to N log log z.
This pays for four powers of z throughout the stated range.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

/-- The absolute log likelihood under the prior has tail smaller
than every inverse power of the log threshold. -/
def PriorDoubleLogTail : Prop :=
  ∀ p : ℝ, 0 < p → ∀ᶠ z : ℝ in atTop,
    M.prior.real {x | z ≤ |log (M.likelihood x)|} ≤ 1/(log z)^p

private theorem time_double_seed_cost {n : ℕ} {c K z r : ℝ}
    (hc : 0 < c) (hz : 1 < z) (hK : K ≤ log z)
    (hh : 1/c ≤ log (log z)) (hub : z ≤ exp (c*population n*log (population n)))
    (hr : 0 ≤ r) (h : r ≤ K * (1/(log z)^(4*c+1))) :
    r^(n+2) ≤ 1/z^4 := by
  have hN : 0 < population n := by unfold population; positivity
  have hl := log_pos hz
  have hcost : log z ≤ c * population n * log (log z) := by
    rcases le_total (log z) (population n) with hlow|hhigh
    · refine hlow.trans ?_
      have hu := (div_le_iff₀ hc).mp hh
      linarith only [mul_le_mul_of_nonneg_right hu hN.le]
    have hu := Real.log_le_log (zero_lt_one.trans hz) hub
    rw [log_exp] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left (Real.log_le_log hN hhigh) (by positivity))
  have hr' : r ≤ exp (-(log (log z) * (4*c))) := by
    refine h.trans ((mul_le_mul_of_nonneg_right hK (by positivity)).trans ?_)
    rw [Real.rpow_add hl,Real.rpow_one,Real.rpow_def_of_pos hl,exp_neg]
    have he := exp_pos (log (log z) * (4*c))
    exact le_of_eq (by field_simp)
  refine (pow_le_pow_left₀ hr hr' (n+2)).trans ?_
  have hn : ((n+2:ℕ) : ℝ) = population n := by simp [population]
  rw [← exp_nat_mul,hn,one_div,← exp_log (zero_lt_one.trans hz)]
  rw [← exp_nat_mul,← exp_neg,exp_le_exp]
  norm_num
  linarith only [hcost]

private theorem time_double_lower (hlog : PriorDoubleLogTail M) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ z : ℝ, population n ^ 3 ≤ z →
      z ≤ exp (c * population n * log (population n)) →
      (runLaw M.toSamplerData n).real {ω | ∃ k, 3*z ≤
        -log (gridTotal (.gaussian M) M.likelihood n ω k)} ≤ C/z^4 := by
  let K := (2:ℝ) * 2^M.T
  have hK : 0 < K := by unfold K; positivity
  have ht : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have ht' := Real.tendsto_log_atTop.comp ht
  obtain ⟨z₀,hz₀⟩ := eventually_atTop.1 (hlog (4*c+1) (by positivity))
  apply time_hold_lower_of_miss M (fun n z => z ≤ exp (c * population n * log (population n)))
  filter_upwards [ht.eventually (eventually_ge_atTop z₀),
    ht'.eventually (eventually_ge_atTop K),
    (Real.tendsto_log_atTop.comp ht').eventually (eventually_ge_atTop (1/c))] with n hn hk hu
  intro z hz hub
  have hN : 1 < population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hz' := (le_self_pow₀ hN.le (by decide : 3 ≠ 0)).trans hz
  have hl := Real.log_le_log (zero_lt_one.trans hN) hz'
  exact time_double_seed_cost hc (hN.trans_le hz') (hk.trans hl)
    (hu.trans (Real.log_le_log (log_pos hN) hl)) hub (mul_nonneg hK.le measureReal_nonneg)
    (mul_le_mul_of_nonneg_left (hz₀ _ (hn.trans hz')) hK.le)

/-- For each fixed positive c, the cubic bound holds through exp(c N log N)
at the strict hit for every sequence of positive tolerances. -/
theorem time_double_log {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hlog : PriorDoubleLogTail M)
    {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ y : ℝ, 1 ≤ y →
      y ≤ exp (c * population n * log (population n)) →
      (runLaw M.toSamplerData n).real {ω | y ≤ sqrt (population n) *
        |log (normalizedRemainder M δ n ω) - log M.evidence|} ≤ C/y^3 := by
  obtain ⟨L,hL,hl⟩ := time_double_lower M hlog hc
  let R := fun n y => y ≤ exp (c * population n * log (population n))
  have hR : ∀ n {u v : ℝ}, u ≤ v → R n v → R n u := fun _ _ _ huv hv => huv.trans hv
  apply time_log_tail_of_total_upto M R hR hδ
  apply time_log_total_tail_of_lower_upto M R hR hL.le
  filter_upwards [hl] with n hn
  intro z hz hRz
  refine (hn z hz hRz).trans (div_le_div_of_nonneg_right
    (le_mul_of_one_le_left hL.le ?_) (by positivity))
  unfold population
  linarith [Nat.cast_nonneg (α := ℝ) n]

end ParticleReview.Shrinking
