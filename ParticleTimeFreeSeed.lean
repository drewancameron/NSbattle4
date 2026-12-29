module

public import ParticleTimeMomentLowerPath
public import ParticleTimeMomentLowerDrift
import all ParticleTimeMomentLower

/-! # One fixed set of initial seeds controls all completed totals

A fixed positive likelihood cutoff can make the initial miss probability
as small as any prescribed exponential in the population. On rows with a
seed above this cutoff and with good replacement probabilities, the same
set of seeds controls every large threshold and every completed index.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

private theorem time_free_cutoff :
    Tendsto (fun z : ℝ => M.prior.real {x | M.likelihood x ≤ exp (-z)}) atTop (𝓝 0) := by
  let B (z : ℝ) := {x | M.likelihood x ≤ exp (-z)}
  have hm : Antitone B := fun _ _ h _ hx =>
    (show M.likelihood _ ≤ _ from hx).trans (exp_le_exp.mpr (neg_le_neg h))
  have he : (⋂ z, B z) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    have h : M.likelihood x ≤ exp (- (1 - log (M.likelihood x))) :=
      mem_iInter.mp hx _
    have hl := (log_le_iff_le_exp (M.likelihood_pos x)).mpr h
    linarith only [hl]
  have h := tendsto_measure_iInter_atTop (μ := M.prior) (s := B) (fun _ =>
    (measurableSet_le (PositivePayoff.likelihood M).measurable measurable_const).nullMeasurableSet)
    hm ⟨0,measure_ne_top _ _⟩
  rw [he,measure_empty] at h
  simpa only [Function.comp_def,ENNReal.toReal_zero,measureReal_def,B] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

/-- For each prescribed exponential rate, use one measurable seed set
independent of the population, the completed index and the tail argument.
The second probability is a joint probability under the original row law. -/
theorem time_free_seed {c : ℝ} (_hc : 0 < c) :
    ∃ (A : Set (Point d)) (C : ℝ), MeasurableSet A ∧ 1 - exp (-c) ≤ M.prior.real A ∧
      0 < C ∧ (∀ n, (runLaw M.toSamplerData n).real {ω | ∀ i, ω.1 i ∉ A} ≤
        exp (-c * population n)) ∧
      ∀ᶠ n in atTop, ∀ z : ℝ, population n ^ 3 ≤ z →
        (runLaw M.toSamplerData n).real {ω | (∃ i, ω.1 i ∈ A) ∧ ∃ k, 3*z ≤
          -log (gridTotal (.gaussian M) M.likelihood n ω k)} ≤ C/z^4 := by
  let K := (2:ℝ) * 2^M.T
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨z₀,hz₀⟩ := ((time_free_cutoff M).eventually
    (gt_mem_nhds (div_pos (exp_pos (-c)) hK))).exists
  obtain ⟨A,hAm,hbad,hA⟩ := time_initial_seed M (exp (-z₀))
  have ha : M.prior.real Aᶜ ≤ exp (-c) := hbad.trans ((lt_div_iff₀' hK).mp hz₀).le
  refine ⟨A, ((13:ℕ).factorial:ℝ) * 2^13, hAm, ?_, by positivity, ?_, ?_⟩
  · rw [probReal_compl_eq_one_sub hAm] at ha
    linarith only [ha]
  · intro n
    rw [time_seed_miss]
    refine (pow_le_pow_left₀ measureReal_nonneg ha (n+2)).trans_eq ?_
    rw [← exp_nat_mul,mul_comm]
    simp [population]
  have ht : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop z₀)] with n hn
  intro z hz
  have hN : 2 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hN' : 1 ≤ population n := one_le_two.trans hN
  have hp := zero_lt_one.trans_le hN'
  have hz' := (le_self_pow₀ hN' (by decide : 3 ≠ 0)).trans hz
  have he : exp (-z) ≤ exp (-z₀) := exp_le_exp.mpr (neg_le_neg (hn.trans hz'))
  let j := ⌈z⌉₊
  have hj : (j:ℝ) ≤ population n * z := by
    have hz0 := (hp.trans_le hz').le
    unfold j
    linarith only [Nat.ceil_lt_add_one hz0,hN'.trans hz',mul_le_mul_of_nonneg_right hN hz0]
  refine (measureReal_mono ?_).trans
    ((time_seed_decay M _ hAm hA n j).trans (time_decay_cost hp hz))
  rintro ω ⟨hg,k,hk⟩
  refine ⟨hg,le_of_not_gt fun hd => ?_⟩
  obtain ⟨i,hi⟩ := hg
  exact hk.not_gt (time_total_clear (.gaussian M) n j ω hz' hj
    ⟨i,he.trans_lt (hA _ hi).1⟩ (he.trans_lt hd) k)

/-- When the cutoff varies, the chance of missing all suitable seeds
appears with the full population power. The other term is the chance of
a low deletion after the seed has had at least `z` opportunities. -/
theorem time_free_total_bound (n : ℕ) {z : ℝ} (hz : population n ≤ z) :
    (runLaw M.toSamplerData n).real {ω | ∃ k, 3*z ≤
      -log (gridTotal (.gaussian M) M.likelihood n ω k)} ≤
    ((2 * 2^M.T) * M.prior.real {x | z ≤ |log (M.likelihood x)|})^(n+2) +
      population n * exp (-z / (2 * population n^2)) := by
  have hN : 2 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp : 0 < population n := by unfold population; positivity
  have hz0 := (hp.trans_le hz).le
  obtain ⟨A,hAm,hbad,hA⟩ := time_initial_seed M (exp (-z))
  have hmiss : (runLaw M.toSamplerData n).real {ω | ∀ i, ω.1 i ∉ A} ≤
      ((2 * 2^M.T) * M.prior.real {x | z ≤ |log (M.likelihood x)|})^(n+2) := by
    rw [time_seed_miss]
    refine pow_le_pow_left₀ measureReal_nonneg (hbad.trans
      (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by positivity))) (n+2)
    intro x hx
    have hh := (log_le_iff_le_exp (M.likelihood_pos x)).mpr
      (show M.likelihood x ≤ exp (-z) from hx)
    exact (le_neg.mpr hh).trans (neg_le_abs _)
  let j := ⌈z⌉₊
  have hj : (j:ℝ) ≤ population n * z := by
    unfold j
    linarith only [Nat.ceil_lt_add_one hz0,hN,hz,mul_le_mul_of_nonneg_right hN hz0]
  have hbound : population n * exp (-(j:ℝ) / (2 * population n^2)) ≤
      population n * exp (-z / (2 * population n^2)) :=
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg (Nat.le_ceil _)) (by positivity))) hp.le
  refine (measureReal_mono ?_).trans ((measureReal_union_le ..).trans
    (add_le_add hmiss ((time_seed_decay M _ hAm hA n j).trans hbound)))
  rintro ω ⟨k,hk⟩
  by_cases he : ∃ i, ω.1 i ∈ A
  · right
    refine ⟨he,le_of_not_gt fun hg => ?_⟩
    obtain ⟨i,hi⟩ := he
    exact hk.not_gt (time_total_clear (.gaussian M) n j ω hz hj ⟨i,(hA _ hi).1⟩ hg k)
  · exact Or.inl (not_exists.mp he)

/-- At the exponential threshold the seed miss cost retains its exact
dependence on the prior tail, with no assumption on its rate. -/
theorem time_free_total :
    ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real {ω | ∃ k, 3 * exp (population n) ≤
      -log (gridTotal (.gaussian M) M.likelihood n ω k)} ≤
      ((2 * 2^M.T) * M.prior.real {x | exp (population n) ≤ |log (M.likelihood x)|})^(n+2) +
        population n * exp (-(exp (population n)) / (2 * population n^2)) := by
  exact Eventually.of_forall fun n => time_free_total_bound M n
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

end ParticleReview.Shrinking
