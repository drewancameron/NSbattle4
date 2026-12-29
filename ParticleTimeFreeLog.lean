module

public import ParticleTimeHoldLower
public import ParticleTimeMomentLog

/-! # Exponential ranges of the log remainder under the original model

The prior probability of a bad seed at threshold N³ tends to zero.
Raising its upper bound to the population power pays for four powers
of any fixed exponential in N. The cutoff can also depend on this
probability row by row.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ : ℕ → ℝ}

/-- A bound on the probability that one initial label is unusable at
the threshold N³. The factor includes the full walk from that seed. -/
def timeSeedBound (n : ℕ) : ℝ :=
  (2 * 2^M.T) * M.prior.real {x | population n ^ 3 ≤ |log (M.likelihood x)|}

theorem timeSeedBound_tendsto : Tendsto (timeSeedBound M) atTop (𝓝 0) := by
  let A (z : ℝ) := {x | z ≤ |log (M.likelihood x)|}
  have hm (z : ℝ) : MeasurableSet (A z) :=
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp (PositivePayoff.likelihood M).measurable.log)
  have ha : Antitone A := fun _ _ h _ hx => h.trans hx
  have he : (⋂ z, A z) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨z,hz⟩ := exists_gt |log (M.likelihood x)|
    exact hz.not_ge (mem_iInter.mp hx z)
  have ht := tendsto_measure_iInter_atTop (μ := M.prior)
    (fun z => (hm z).nullMeasurableSet) ha ⟨0, measure_ne_top _ _⟩
  rw [he,measure_empty] at ht
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hp := (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp hN
  have h := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (ht.comp hp)).const_mul ((2:ℝ) * 2^M.T)
  unfold timeSeedBound
  simpa only [ENNReal.toReal_zero,mul_zero,Function.comp_def,measureReal_def,A] using h

/-- The cutoff may be exp(cₙ N) whenever the single-seed bound at N³
is at most exp(−4cₙ). This formulation includes a zero bound. -/
theorem time_free_log_upto (hδ : ∀ n, 0 < δ n) {c : ℕ → ℝ}
    (hc : ∀ᶠ n in atTop, timeSeedBound M n ≤ exp (-4 * c n)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ y : ℝ, 1 ≤ y → y ≤ exp (c n * population n) →
      (runLaw M.toSamplerData n).real {ω | y ≤ sqrt (population n) *
        |log (normalizedRemainder M δ n ω) - log M.evidence|} ≤ C / y ^ 3 := by
  let R := fun n y => y ≤ exp (c n * population n)
  have hR : ∀ n {u v : ℝ}, u ≤ v → R n v → R n u := fun _ _ _ huv hv => huv.trans hv
  have hm : ∀ᶠ n in atTop, ∀ z : ℝ, population n ^ 3 ≤ z → R n z →
      ((2 * 2^M.T) * M.prior.real {x | z ≤ |log (M.likelihood x)|})^(n+2) ≤ 1/z^4 := by
    filter_upwards [hc] with n hn
    intro z hz hub
    have hp : 0 < z := lt_of_lt_of_le (by unfold population; positivity) hz
    have hb : (2 * 2^M.T) * M.prior.real {x | z ≤ |log (M.likelihood x)|} ≤ exp (-4 * c n) :=
      le_trans (mul_le_mul_of_nonneg_left
        (measureReal_mono (fun _ hx => hz.trans hx)) (by positivity)) hn
    refine (pow_le_pow_left₀ (by positivity) hb (n+2)).trans ?_
    refine le_trans ?_ (one_div_le_one_div_of_le (pow_pos hp 4)
      (pow_le_pow_left₀ hp.le (show z ≤ exp (c n * population n) from hub) 4))
    rw [← exp_nat_mul,← exp_nat_mul,one_div,← exp_neg,exp_le_exp]
    simp only [Nat.cast_add,Nat.cast_ofNat,population]
    exact le_of_eq (by ring)
  obtain ⟨L,hL,hl⟩ := time_hold_lower_of_miss M R hm
  apply time_log_tail_of_total_upto M R hR hδ
  apply time_log_total_tail_of_lower_upto M R hR hL.le
  filter_upwards [hl] with n hn
  intro z hz hRz
  refine (hn z hz hRz).trans (div_le_div_of_nonneg_right
    (le_mul_of_one_le_left hL.le ?_) (by positivity))
  unfold population
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- No prior tail hypothesis is needed through exp(c N) for any fixed c. -/
theorem time_free_log (hδ : ∀ n, 0 < δ n) (c : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ y : ℝ, 1 ≤ y → y ≤ exp (c * population n) →
      (runLaw M.toSamplerData n).real {ω | y ≤ sqrt (population n) *
        |log (normalizedRemainder M δ n ω) - log M.evidence|} ≤ C / y ^ 3 :=
  time_free_log_upto M hδ (c := fun _ => c)
    ((timeSeedBound_tendsto M).eventually_le_const (exp_pos _))

end ParticleReview.Shrinking
