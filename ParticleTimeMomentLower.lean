module

public import ParticleTimeMomentLowerPath
public import ParticleTimeMomentLowerDrift

/-! # Lower tail for all completed denominators

A polynomial tail of any positive order for the initial log likelihood
is enough. Failure to find even one good seed costs the population
power of the prior error. Once found, that seed gives geometric decay
of the fraction of low labels.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

private theorem time_decay_cost {N z : ℝ} (hn : 0 < N) (hz : N^3 ≤ z) :
    N * exp (-(⌈z⌉₊:ℝ) / (2 * N^2)) ≤ ((13:ℕ).factorial:ℝ) * 2^13 / z^4 := by
  have hz' : 0 < z := (by positivity : 0 < N^3).trans_le hz
  let x := z/(2*N^2)
  have hx : 0 < x := by unfold x; positivity
  have hle : -(⌈z⌉₊:ℝ)/(2*N^2) ≤ -x := by
    rw [neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_right (Nat.le_ceil _) (by positivity))
  have hp : N^27 ≤ z^9 := by
    simpa only [← pow_mul] using pow_le_pow_left₀ (by positivity : 0 ≤ N^3) hz 9
  refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hle) hn.le).trans ?_
  have h := Real.pow_div_factorial_le_exp x hx.le 13
  rw [exp_neg]
  refine (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h) hn.le).trans ?_
  calc
    _ = ((13:ℕ).factorial:ℝ)*2^13 * N^27 / z^13 := by unfold x; field_simp
    _ ≤ ((13:ℕ).factorial:ℝ)*2^13 * z^9 / z^13 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) (by positivity)
    _ = _ := by field_simp

private theorem time_seed_miss {A : Set (Point d)} (n : ℕ) :
    (runLaw M.toSamplerData n).real {ω | ∀ i, ω.1 i ∉ A} = (M.prior.real Aᶜ)^(n+2) := by
  have he : {ω : Noise M.toSamplerData n | ∀ i, ω.1 i ∉ A} =
      (univ.pi fun _ : Label n => Aᶜ) ×ˢ univ := by
    ext ω
    simp [Set.mem_pi]
  rw [he,measureReal_def,runLaw,Measure.prod_prod,measure_univ,mul_one,
    Measure.pi_pi,Finset.prod_const,Finset.card_univ,Fintype.card_fin,ENNReal.toReal_pow]
  rfl

/-- With a polynomial prior log tail of any positive order, the bound
covers all completed indices under the full row law for large populations. -/
theorem time_log_lower_tail (hlog : ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ z : ℝ, 1 ≤ z →
    M.prior.real {x | z ≤ |log (M.likelihood x)|} ≤ C / z^a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ z : ℝ, population n ^ 3 ≤ z →
      (runLaw M.toSamplerData n).real {ω | ∃ k, 3*z ≤
        -log (gridTotal (.gaussian M) M.likelihood n ω k)} ≤ C/z^4 := by
  obtain ⟨a,C,ha,hC,ht⟩ := hlog
  obtain ⟨m,hm⟩ := exists_nat_gt (4/a)
  let K := 2 * 2^M.T * C
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K^m + ((13:ℕ).factorial:ℝ) * 2^13,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop m] with n hn
  intro z hz
  have hN : 2 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hN' : 1 ≤ population n := one_le_two.trans hN
  have hp := zero_lt_one.trans_le hN'
  have hz' := (le_self_pow₀ hN' (by decide : 3 ≠ 0)).trans hz
  have hz1 := hN'.trans hz'
  have hz0 := zero_lt_one.trans_le hz1
  obtain ⟨A,hAm,hbad,hA⟩ := time_initial_seed M (exp (-z))
  have hA' : M.prior.real Aᶜ ≤ K/z^a := by
    unfold K
    rw [mul_div_assoc]
    refine hbad.trans (mul_le_mul_of_nonneg_left ((measureReal_mono ?_).trans (ht z hz1))
      (by positivity))
    intro x hx
    have hh := Real.log_le_log (M.likelihood_pos x) (show M.likelihood x ≤ exp (-z) from hx)
    rw [log_exp] at hh
    exact (neg_le_neg hh).trans' (neg_neg z).symm.le |>.trans (neg_le_abs _)
  have hmiss : (runLaw M.toSamplerData n).real {ω | ∀ i, ω.1 i ∉ A} ≤ K^m/z^4 := by
    rw [time_seed_miss]
    refine (pow_le_pow_of_le_one measureReal_nonneg measureReal_le_one
      (show m ≤ n+2 by omega)).trans ((pow_le_pow_left₀ measureReal_nonneg hA' m).trans ?_)
    rw [div_pow,← Real.rpow_mul_natCast hz0.le,← Real.rpow_natCast z 4]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le hz1
    rw [mul_comm]
    exact_mod_cast ((div_lt_iff₀ ha).mp hm).le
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

end ParticleReview.Shrinking
