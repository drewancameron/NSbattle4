module

public import ParticleTimeTravelExceptionalSteps
import all ParticleTimeDoubleFar

/-! # The exceptional construction fits the travel epoch

The number of required records is bounded independently of the row.
The low-improvement holding cost is exponential in population because
the log in the holding time cancels the one in the acceptance bound.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real Set NestedSampling
namespace ParticleReview.Shrinking

private theorem travel_hold_rate {N : ℝ} {m T : ℕ}
    (hl : 4 ≤ log N) (hm : (m:ℝ) ≤ 4*N*log N) :
    exp (-(16*T*N)) ≤ ((1-2*(1/log N))^T)^m := by
  have hp : 0 < log N := by linarith only [hl]
  have hb : exp (-(4/log N)) ≤ 1-2*(1/log N) := by
    rw [exp_neg,← one_div]
    refine (one_div_le_one_div_of_le (by positivity : 0 < 4/log N + 1)
      (add_one_le_exp _)).trans ?_
    rw [div_le_iff₀ (by positivity)]
    field_simp
    nlinarith only [hl]
  refine le_trans ?_ (pow_le_pow_left₀ (pow_nonneg (exp_pos _).le _)
    (pow_le_pow_left₀ (exp_pos _).le hb T) m)
  rw [← exp_nat_mul,← exp_nat_mul,exp_le_exp]
  have he := mul_le_mul_of_nonneg_right hm (show (0:ℝ) ≤ T*(4/log N) by positivity)
  have heq : 4*N*log N*(T*(4/log N)) = 16*T*N := by field_simp; ring
  linarith only [he.trans_eq heq]

private theorem travel_force_rate (n : ℕ) (C : ℝ) :
    exp (-((C+2)*population n)) ≤ exp (-(C*population n))/(n+1:ℝ)/2 := by
  have h : (n:ℝ)+2 ≤ exp (population n) := by
    unfold population
    linarith only [add_one_le_exp ((n:ℝ)+2)]
  have h₁ : (n:ℝ)+1 ≤ exp (population n) := by linarith only [h]
  have h₂ : 2 ≤ exp (population n) := by linarith only [h,Nat.cast_nonneg (α := ℝ) n]
  rw [le_div_iff₀ (by norm_num),le_div_iff₀ (by positivity)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h₂ (exp_pos _).le) h₁
    (by positivity) (by positivity)).trans_eq ?_
  rw [← exp_add,← exp_add]
  congr 1
  ring

private theorem travel_half_length {n T m : ℕ}
    (ht : (T:ℝ)+1 ≤ population n) (hl : 4 ≤ log (population n))
    (hm : (m:ℝ) ≤ 4*population n * log (population n)) :
    T+1+(n+2+(n+2)+m) ≤ 2*timeTravelHalf T n := by
  let N := population n
  have hp : 0 < N := by unfold N population; positivity
  have hL : 1 ≤ log N := by unfold N; linarith
  have h₂ : N * (log N)^2 ≤ (timeTravelHalf T n:ℝ) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (Nat.le_add_left 2 T)) hp.le).trans
      (Nat.le_ceil _)
  have hh : 3*N+4*N*log N ≤ 2*N*log N^2 := by
    have h : 3+4*log N ≤ 2*log N^2 := by
      have hl' : 4 ≤ log N := hl
      nlinarith only [hl']
    linarith only [mul_le_mul_of_nonneg_left h hp.le]
  have ha : (T:ℝ)+1+(N+N+m) ≤ 2*(timeTravelHalf T n:ℝ) := by
    unfold N at *
    linarith only [ht,hm,hh,h₂]
  unfold N population at ha
  exact_mod_cast ha

/-- Common scale for the agreement, holding and strict-record factors.
The deterministic inputs are the constants in the two kernel estimates. -/
theorem time_travel_exceptional_scale {δ : ℕ → ℝ} {ρ C D : ℝ}
    (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ))
    (T : ℕ) (hC : 0 < C) (hD : 0 < D) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ n in atTop,
      let N := population n
      let α := 1/log N
      let p := exp (-(C*N))
      exp (-N) ≤ α ∧ p/(n+1:ℝ) ∈ Icc (0:ℝ) 1 ∧ 2*α ≤ 1 ∧
      T+1+(n+2+(n+2)+holdLength n (δ n)) ≤ 2*timeTravelHalf T n ∧
      exp (-(K*N)) ≤ (p/(n+1:ℝ)/2)^(T+1) *
        (((1-2*α)^T)^(holdLength n (δ n)) * (2*exp (-D*N))) := by
  have ht : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  let K := ((T:ℝ)+1)*(C+2)+16*T+D
  refine ⟨K,?_,?_⟩
  · unfold K
    nlinarith [Nat.cast_nonneg (α := ℝ) T]
  filter_upwards [ht.eventually_ge_atTop (1+2/ρ),ht.eventually_ge_atTop ((T:ℝ)+1),
    (tendsto_log_atTop.comp ht).eventually_ge_atTop 4,
    hρ.eventually (lt_mem_nhds (half_lt_self hr))] with n hn ht' hl hρ'
  intro N α p
  have hN : 0 < N := by unfold N population; positivity
  have hL : 4 ≤ log N := hl
  have hL' : 0 < log N := by linarith only [hL]
  have hm := double_far_length (hδ n) hr hρ' hn (by change 1 ≤ log N; linarith only [hL])
  refine ⟨?_,⟨by unfold p; positivity,?_⟩,?_,travel_half_length ht' hl hm,?_⟩
  · rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le hL' (by linarith only [log_le_sub_one_of_pos hN,add_one_le_exp N])
  · rw [div_le_iff₀ (by positivity)]
    exact (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hC.le hN.le))).trans
      (by simp)
  · unfold α
    rw [← mul_div_assoc,div_le_iff₀ hL']
    linarith only [hL]
  · have ha := travel_hold_rate (T := T) hl hm
    have he : exp (-D*N) ≤ 2*exp (-D*N) := le_mul_of_one_le_left (exp_pos _).le (by norm_num)
    refine le_trans (le_of_eq ?_) (mul_le_mul
      (pow_le_pow_left₀ (exp_pos _).le (travel_force_rate n C) (T+1))
      (mul_le_mul ha he (exp_pos _).le ((exp_pos _).le.trans ha))
      (by positivity) (by positivity))
    rw [← exp_nat_mul,← exp_add,← exp_add,Nat.cast_succ]
    congr 1
    unfold K N
    ring

end ParticleReview.Shrinking
