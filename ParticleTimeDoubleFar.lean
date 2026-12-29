module

public import ParticleTimeHoldSize
import all ParticleTimeHoldFar

/-! # Cubic tails beyond the mesh block scale

At the population mesh the block needs at most 4 N log N deletions
after the cloud reaches agreement. The first two populations of births
pay the factor 1/N per birth, with one extra charge for the tracked
label. The logarithmic cost of the whole block is at most O(N log N).
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real Set NestedSampling
namespace ParticleReview.Shrinking

private theorem double_far_length {n : ℕ} {δ ρ : ℝ} (hδ : 0 < δ) (hr : 0 < ρ)
    (hρ : ρ/2 < population n * δ) (hn : 1+2/ρ ≤ population n) (hl : 1 ≤ log (population n)) :
    (holdLength n δ:ℝ) ≤ 4 * population n * log (population n) := by
  have hN : 1 ≤ population n := (le_add_of_nonneg_right (by positivity : 0 ≤ 2/ρ)).trans hn
  have hp := zero_lt_one.trans_le hN
  have hi : 1/δ ≤ 2/ρ * population n := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hδ hr]
    linarith only [hρ]
  have h : (1+δ)/δ ≤ (population n)^2 := by
    rw [add_div, div_self hδ.ne']
    linarith only [hi,hN,mul_le_mul_of_nonneg_right hn hp.le]
  have he := log_le_log (by positivity) h
  rw [log_pow, Nat.cast_ofNat] at he
  have hx : 0 ≤ log ((1+δ)/δ) :=
    log_nonneg ((one_le_div hδ).mpr (le_add_of_nonneg_left zero_le_one))
  have hu := Nat.ceil_lt_add_one (mul_nonneg hp.le (add_nonneg zero_le_one hx))
  unfold holdLength
  linarith only [hu,hN,mul_le_mul_of_nonneg_left he hp.le,mul_le_mul_of_nonneg_left hl hp.le]

private theorem double_far_cost {N b : ℝ} {a m : ℕ}
    (hb : b ∈ Ioc (0:ℝ) 1) (hN : 1 ≤ N) (hl : 1 ≤ log N)
    (ha : (a:ℝ) ≤ 3*N) (hm : (m:ℝ) ≤ 4*N*log N) :
    exp (-((16-7*log b)*N*log N)) ≤ (b/N)^a*b^m ∧
    2*((a:ℝ)+m) ≤ exp ((16-7*log b)*N*log N) := by
  have hb' := hb.1
  have hp := zero_lt_one.trans_le hN
  have hl' := zero_le_one.trans hl
  have hs : (a:ℝ)+m ≤ 7*N*log N := by
    linarith only [ha,hm,mul_le_mul_of_nonneg_left hl hp.le]
  have hlog := log_nonpos hb'.le hb.2
  constructor
  · apply (le_log_iff_exp_le (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_div hb'.ne' hp.ne']
    linarith only [mul_le_mul_of_nonpos_right hs hlog,
      mul_le_mul_of_nonneg_right ha hl',mul_nonneg hp.le hl']
  · linarith only [hs,mul_nonpos_of_nonpos_of_nonneg hlog (mul_nonneg hp.le hl'),
      mul_nonneg hp.le hl',add_one_le_exp ((16-7*log b)*N*log N)]

/-- A geometric bound with separate costs for preparation and agreement
gives the cubic tail above exp(c N log N) at every positive finite mesh
limit. The probability inequality is uniform over all larger thresholds. -/
theorem time_double_far {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    {X : ∀ n, Ω n → ℕ} {b : ℝ} {δ : ℕ → ℝ} {ρ : ℝ}
    (hb : b ∈ Ioc (0:ℝ) 1) (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ))
    (hs : ∀ n j : ℕ, (P n).real {ω | j*(n+2+(n+2)+holdLength n (δ n)+1) < X n ω} ≤
      (1-(b/population n)^(n+2+(n+2)+1)*b^(holdLength n (δ n)))^j) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ y : ℝ, exp (c * population n * log (population n)) ≤ y →
      (P n).real {ω | y ≤ (X n ω:ℝ)} ≤ 1/y^3 := by
  let C := 16-7*log b
  have hC : 0 < 4*C := by unfold C; linarith only [log_nonpos hb.1.le hb.2]
  refine ⟨4*C,hC,?_⟩
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hL := tendsto_log_atTop.comp hN
  have hey : Tendsto (fun n => exp (4*C * population n * log (population n))) atTop atTop :=
    tendsto_exp_atTop.comp ((hN.const_mul_atTop hC).atTop_mul_atTop₀ hL)
  obtain ⟨Y,hY⟩ := eventually_atTop.1 hold_far_log
  filter_upwards [hN.eventually_ge_atTop (1+2/ρ),hL.eventually_ge_atTop 1,
    hρ.eventually (lt_mem_nhds (half_lt_self hr)),hey.eventually_ge_atTop Y] with n hn hl hd he
  have h1 : 1 ≤ population n := (le_add_of_nonneg_right (by positivity : 0 ≤ 2/ρ)).trans hn
  have hp := zero_lt_one.trans_le h1
  have ha : ((n+2+(n+2)+1:ℕ):ℝ) ≤ 3*population n := by
    simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
    change population n + population n + 1 ≤ _
    linarith only [h1]
  have hm := double_far_length (hδ n) hr hd hn hl
  obtain ⟨hprob,hsize⟩ := double_far_cost hb h1 hl ha hm
  have hb' : b/population n ≤ 1 := (div_le_one hp).mpr (hb.2.trans h1)
  have hbase : (b/population n)^(n+2+(n+2)+1)*b^(holdLength n (δ n)) ≤ 1 :=
    (mul_le_of_le_one_left (pow_nonneg hb.1.le _)
      (pow_le_one₀ (div_nonneg hb.1.le hp.le) hb')).trans (pow_le_one₀ hb.1.le hb.2)
  intro y hy
  refine hold_far_row (P n) (by omega) hbase (hs n)
    ((exp_pos _).trans_le hy) (hY y (he.trans hy)) ?_
  have hroot : exp (2*C*population n*log (population n)) ≤ sqrt y := by
    apply Real.le_sqrt_of_sq_le
    rw [← exp_nat_mul,Nat.cast_ofNat]
    convert hy using 2
    ring
  rw [Nat.add_right_comm (n+2+(n+2)) (holdLength n (δ n)) 1,Nat.cast_add]
  refine hsize.trans (le_trans ?_ (mul_le_mul hroot hprob (exp_pos _).le (sqrt_nonneg _)))
  rw [← exp_add,exp_le_exp]
  unfold C
  linarith

end ParticleReview.Shrinking
