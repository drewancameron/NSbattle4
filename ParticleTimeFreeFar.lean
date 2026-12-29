module

public import ParticleTimeHoldLaw
import all ParticleTimeDoubleFar

/-! # Explicit upper cutoff for a positive mesh ratio

For the last phase of a successful block the negative log probability
costs at most T log 2 per birth. There are N log N + O(N) such births.
The two factorials reduce preparation to O(N) in the exponent.
The linear term also absorbs the length of the block and rounding.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real Set NestedSampling
namespace ParticleReview.Shrinking

private theorem free_far_row {E : Type*} [MeasurableSpace E] (P : Measure E)
    [IsProbabilityMeasure P] {X : E → ℕ} {m : ℕ} {p y : ℝ} (hm : 0 < m)
    (hp' : 0 ≤ p) (hp : p ≤ 1) (hs : ∀ j, P.real {ω | j*m < X ω} ≤ (1-p)^j)
    (hy : 0 < y) (hb : (3*log y + 1) * (2 * (m:ℝ)) ≤ y * p) :
    P.real {ω | y ≤ (X ω:ℝ)} ≤ 1/y^3 := by
  let j := ⌊y/(2*(m:ℝ))⌋₊
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hj : (j:ℝ) * m < y := by
    have h := (le_div_iff₀ (by positivity : (0:ℝ) < 2*m)).mp
      (show (j:ℝ) ≤ y/(2*(m:ℝ)) from Nat.floor_le (by positivity))
    linarith only [h,hy]
  have hk : 3 * log y ≤ (j:ℝ) * p := by
    have h : y < ((j:ℝ)+1) * (2*m) :=
      (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
    have ha : 3*log y + 1 ≤ ((j:ℝ)+1) * p := by
      apply le_of_mul_le_mul_right _ (by positivity : 0 < 2*(m:ℝ))
      rw [mul_right_comm _ p]
      exact hb.trans (mul_le_mul_of_nonneg_right h.le hp')
    linarith only [ha,hp]
  calc
    _ ≤ P.real {ω | j*m < X ω} := by
      refine measureReal_mono fun ω hω => ?_
      have h := hj.trans_le (show y ≤ (X ω:ℝ) from hω)
      change j*m < X ω
      exact_mod_cast h
    _ ≤ (1-p)^j := hs j
    _ ≤ exp (-p)^j := pow_le_pow_left₀ (sub_nonneg.mpr hp) (one_sub_le_exp_neg p) _
    _ ≤ 1/y^3 := by
      rw [← exp_nat_mul, ← le_log_iff_exp_le (by positivity), one_div, log_inv, log_pow]
      norm_num
      linarith only [hk]

private theorem free_far_length {n : ℕ} {δ ρ : ℝ} (hδ : 0 < δ) (hr : 0 < ρ)
    (hρ : ρ/2 < population n * δ) (hn : 1 ≤ population n) :
    (holdLength n δ:ℝ) ≤ population n * (2 + log (1+2/ρ) + log (population n)) := by
  have hp := zero_lt_one.trans_le hn
  have hi : 1/δ ≤ 2/ρ * population n := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hδ hr]
    linarith only [hρ]
  have h : (1+δ)/δ ≤ (1+2/ρ) * population n := by
    rw [add_div, div_self hδ.ne',add_mul,one_mul]
    linarith only [hi,hn]
  have he := log_le_log (by positivity) h
  rw [log_mul (by positivity) hp.ne'] at he
  have hx : 0 ≤ log ((1+δ)/δ) :=
    log_nonneg ((one_le_div hδ).mpr (le_add_of_nonneg_left zero_le_one))
  have hu := Nat.ceil_lt_add_one (mul_nonneg hp.le (add_nonneg zero_le_one hx))
  unfold holdLength
  linarith only [hu,hn,mul_le_mul_of_nonneg_left he hp.le]

private theorem free_far_size {N : ℝ} {a m : ℕ} (hN : 1 ≤ N) (ha : (a:ℝ) = 2*N + 1)
    (hm : (m:ℝ) ≤ 4*N*log N) :
    2*((a:ℝ)+m) ≤ exp (6*N) := by
  have hp := zero_lt_one.trans_le hN
  have he := Real.pow_div_factorial_le_exp (6*N) (by positivity) 2
  norm_num at he
  linarith only [ha,hm,he,mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hp) hp.le,
    hN,mul_le_mul_of_nonneg_left hN hp.le]

/-- A cutoff with a linear correction to the leading log cost. -/
def timeMeshBound (D K : ℝ) (n : ℕ) : ℝ :=
  exp (D * population n * log (population n) + K * population n)

private theorem free_far_factorial {n : ℕ} {b : ℝ} (hb : b ∈ Ioc (0:ℝ) 1) :
    exp ((log (b/2)-1) * population n) ≤
      ((n+2).factorial:ℝ)*(b/(2*population n))^(n+2) := by
  have hn : 0 < population n := by unfold population; positivity
  have hb' := hb.1
  have hn' : ((n+2:ℕ) : ℝ) = population n := by simp [population]
  have hf := Real.pow_div_factorial_le_exp (population n) hn.le (n+2)
  rw [sub_mul,one_mul,exp_sub,mul_comm,← hn',exp_nat_mul,exp_log (by positivity), hn']
  rw [show b/(2*population n) = b/2/population n by ring,div_pow (b/2) (population n)]
  have hd := (div_le_iff₀ (by positivity)).mp hf
  field_simp
  linarith only [hd]

private theorem free_far_cost {n : ℕ} {b ρ : ℝ} {m T : ℕ}
    (hb : b ∈ Ioc (0:ℝ) 1)
    (hm : (m:ℝ) ≤ population n * (2 + log (1+2/ρ) + log (population n))) :
    exp (-((T:ℝ)*log 2*population n*log (population n) +
      (3 - 2*log (b/2) + T*log 2*(2+log (1+2/ρ)))*population n)) ≤
      (((n+2).factorial:ℝ)*(b/(2*population n))^(n+2))^2 *
        ((1/2:ℝ)^T)^m / population n := by
  have hn : 0 < population n := by unfold population; positivity
  have hT : 0 ≤ (T:ℝ)*log 2 := mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num))
  refine le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (exp_pos _).le (free_far_factorial (n := n) hb) 2)
    (by positivity : 0 ≤ ((1/2:ℝ)^T)^m)) hn.le)
  apply (le_log_iff_exp_le (by positivity)).mp
  rw [log_div (by positivity) hn.ne',log_mul (by positivity) (by positivity),
    log_pow,log_exp,log_pow,log_pow,one_div,log_inv,Nat.cast_ofNat]
  linarith only [log_le_sub_one_of_pos hn,mul_le_mul_of_nonneg_right hm hT]

private theorem free_far_budget {D K : ℝ} (hd : 0 ≤ D) (hk : 0 ≤ K) :
    ∀ᶠ n in atTop, ∀ y : ℝ, timeMeshBound D (K+7) n ≤ y →
      (3*log y + 1) * exp (6*population n) ≤
        y * exp (-(D*population n*log (population n) + K*population n)) := by
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  filter_upwards [hN.eventually_ge_atTop 1,
    ((tendsto_exp_div_pow_atTop 2).comp hN).eventually_ge_atTop
      (3*D + 3*(K+7) + 4)] with n hn he
  have hp := zero_lt_one.trans_le hn
  let r := timeMeshBound D (K+7) n
  have hr : 0 < r := exp_pos _
  have h0 : 3*log r + 4 ≤ exp (population n) := by
    unfold r timeMeshBound
    rw [log_exp]
    have ha := (le_div_iff₀ (by positivity : 0 < population n ^ 2)).mp he
    have hb : population n ≤ population n ^ 2 := le_self_pow₀ hn (by decide)
    linarith only [ha,mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hp)
      (show 0 ≤ D*population n by positivity), mul_nonneg hd hp.le,hn,hb,
      mul_le_mul_of_nonneg_left hb hk]
  intro y hy
  have hy' := hr.trans_le hy
  have hf : 1 ≤ y/r := (one_le_div hr).mpr hy
  have h1 : 3*log y + 1 ≤ y/r * exp (population n) := by
    have h := log_le_sub_one_of_pos (div_pos hy' hr)
    rw [log_div hy'.ne' hr.ne'] at h
    have hb : 3 ≤ exp (population n) := by
      have hl : 1 ≤ r := one_le_exp (add_nonneg
        (mul_nonneg (by positivity) (log_nonneg hn)) (by positivity))
      linarith only [h0,log_nonneg hl]
    linarith only [h,h0,mul_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr hb)]
  refine (mul_le_mul_of_nonneg_right h1 (exp_pos _).le).trans_eq ?_
  unfold r timeMeshBound
  rw [div_eq_mul_inv,← exp_neg,mul_assoc y,mul_assoc y,← exp_add,← exp_add]
  congr 2
  ring

/-- A geometric block bound with the two factorials yields a cubic
tail beyond exp(T log(2) N log(N) + O(N)). -/
theorem time_free_far {d : ℕ} (M : Model d) {δ : ℕ → ℝ} {ρ b : ℝ}
    (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ))
    (hb : b ∈ Ioc (0:ℝ) 1)
    (hs : ∀ n j : ℕ, let m := holdLength n (δ n)
      (runLaw M.toSamplerData n).real
        {ω | j*(n+2+(n+2)+m+1) < stopIndex M.toSamplerData n ω (δ n)} ≤
      (1 - (((n+2).factorial:ℝ)*(b/(2*population n))^(n+2))^2 *
        ((1/2:ℝ)^M.T)^m / population n)^j) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, ∀ y : ℝ,
      timeMeshBound (M.T*log 2) K n ≤ y →
      (runLaw M.toSamplerData n).real {ω | y ≤ (stopIndex M.toSamplerData n ω (δ n):ℝ)}
        ≤ 1/y^3 := by
  let K := 3 - 2*log (b/2) + M.T*log 2*(2+log (1+2/ρ))
  have hd : 0 ≤ (M.T:ℝ)*log 2 := mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num))
  have hb0 := hb.1
  have hk : 0 ≤ K := by
    have hl := log_nonpos (by positivity : 0 ≤ b/2) (by linarith [hb.2])
    have hl' : 0 ≤ log (1+2/ρ) := log_nonneg (le_add_of_nonneg_right (by positivity))
    exact add_nonneg (by linarith) (mul_nonneg hd (by positivity))
  refine ⟨K+7,by positivity,?_⟩
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  filter_upwards [hN.eventually_ge_atTop (1+2/ρ), (tendsto_log_atTop.comp hN).eventually_ge_atTop 1,
    hρ.eventually (lt_mem_nhds (half_lt_self hr)),free_far_budget hd hk] with n hn hl ht h
  have h1 : 1 ≤ population n := (le_add_of_nonneg_right (by positivity : 0 ≤ 2/ρ)).trans hn
  have hp := zero_lt_one.trans_le h1
  have ha : ((n+2+(n+2)+1:ℕ):ℝ) = 2*population n+1 := by
    simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
    unfold population
    ring
  have hprob := free_far_cost (T := M.T) hb (free_far_length (hδ n) hr ht h1)
  have hsize := free_far_size h1 ha (double_far_length (hδ n) hr ht hn hl)
  have hbase := measureReal_nonneg.trans (hs n 1)
  rw [pow_one,sub_nonneg] at hbase
  intro y hy
  have hy1 : 1 ≤ y := (one_le_exp (add_nonneg (mul_nonneg (mul_nonneg hd hp.le)
    (zero_le_one.trans hl)) (by positivity))).trans hy
  have hy0 := zero_lt_one.trans_le hy1
  refine free_far_row (runLaw M.toSamplerData n) (by omega) (by positivity) hbase (hs n) hy0 ?_
  rw [Nat.add_right_comm (n+2+(n+2)) (holdLength n (δ n)) 1,Nat.cast_add]
  exact (mul_le_mul_of_nonneg_left hsize (by have := log_nonneg hy1; positivity)).trans
    ((h y hy).trans (mul_le_mul_of_nonneg_left hprob hy0.le))

end ParticleReview.Shrinking
