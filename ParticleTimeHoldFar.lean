module

public import Challenge
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # A cubic upper tail far beyond the geometric block scale

The cost in log probability of a successful block is at most of order
N^(3/2) log N. At any threshold y above exp(c N²), the available blocks
therefore give an exponent at least 3 log y, even after rounding.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real NestedSampling
namespace ParticleReview.Shrinking

private theorem hold_log_sqrt :
    Tendsto (fun y : ℝ => log y / sqrt y) atTop (𝓝 0) := by
  simpa only [sqrt_eq_rpow] using
    (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).tendsto_div_nhds_zero

private theorem hold_far_log : ∀ᶠ y : ℝ in atTop, 3 * log y + 1 ≤ sqrt y := by
  have h : Tendsto (fun y : ℝ => (3 * log y + 1) / sqrt y) atTop (𝓝 0) := by
    simpa only [add_div, mul_div_assoc, mul_zero, add_zero] using
      (hold_log_sqrt.const_mul 3).add (tendsto_sqrt_atTop.const_div_atTop 1)
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one),
    eventually_gt_atTop (0:ℝ)] with y hy hy'
  exact (div_le_one (sqrt_pos_of_pos hy')).mp (le_of_lt hy)

private theorem hold_far_block {N r c : ℝ} {m : ℕ} (hN : 0 < N) (hr : 0 < r) (hc : 0 < c)
    (hb : (m:ℝ) ≤ N^(3/2:ℝ)) (hl : (log (2/r) + log N) / sqrt N ≤ c/4)
    (hg : 8/c ≤ sqrt N) :
    exp (-(c * N^2 / 4)) ≤ (r/(2*N))^m ∧ 2 * (m:ℝ) ≤ exp (c * N^2 / 4) := by
  have ha : (m:ℝ) * (c/4 * sqrt N) ≤ c * N^2 / 4 := by
    refine (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ c/4 * sqrt N)).trans ?_
    have h : N^(3/2:ℝ) * sqrt N = N^2 := by
      rw [sqrt_eq_rpow, ← Real.rpow_add hN, show (3:ℝ)/2 + 1/2 = 2 by norm_num, rpow_two]
    linarith only [congrArg (fun z => c * z) h]
  constructor
  · apply (le_log_iff_exp_le (by positivity)).mp
    rw [log_pow, log_div hr.ne' (by positivity), log_mul (by norm_num) hN.ne']
    rw [log_div (by norm_num) hr.ne'] at hl
    have h := mul_le_mul_of_nonneg_left ((div_le_iff₀ (sqrt_pos_of_pos hN)).mp hl)
      (Nat.cast_nonneg m)
    linarith only [h,ha]
  · have h := mul_le_mul_of_nonneg_left ((div_le_iff₀ hc).mp hg) (Nat.cast_nonneg m)
    linarith only [h,ha,add_one_le_exp (c * N^2 / 4)]

private theorem hold_far_row {E : Type*} [MeasurableSpace E] (P : Measure E)
    [IsProbabilityMeasure P] {X : E → ℕ} {m : ℕ} {p y : ℝ} (hm : 0 < m)
    (hp : p ≤ 1) (hs : ∀ j, P.real {ω | j*m < X ω} ≤ (1-p)^j)
    (hy : 0 < y) (hl : 3 * log y + 1 ≤ sqrt y) (hb : 2 * (m:ℝ) ≤ sqrt y * p) :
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
    have ha : sqrt y < ((j:ℝ)+1) * p := by
      apply lt_of_mul_lt_mul_left _ (sqrt_nonneg y)
      rw [← sq, sq_sqrt hy.le]
      have hmj := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (j:ℝ)+1)
      exact h.trans_le (by linarith only [hmj])
    linarith only [ha,hl,hp]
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

/-- A geometric survival estimate in blocks gives a uniform cubic bound
above exp(c N²) for every fixed c > 0. The index needs no measurability
assumption because all event comparisons use outer measure. -/
theorem time_hold_far {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, Ω n → ℕ} {r c : ℝ} {m : ℕ → ℕ}
    (hr : 0 < r) (hm : ∀ n, 0 < m n)
    (hbound : ∀ᶠ n in atTop, (m n:ℝ) ≤ population n ^ (3/2:ℝ))
    (hs : ∀ n j, (P n).real {ω | j*m n < X n ω} ≤ (1-(r/(2*population n))^(m n))^j)
    (hc : 0 < c) : ∀ᶠ n in atTop, ∀ y : ℝ, exp (c * population n ^ 2) ≤ y →
      (P n).real {ω | y ≤ (X n ω:ℝ)} ≤ 1/y^3 := by
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n => (log (2/r) + log (population n)) / sqrt (population n))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, add_div, zero_add] using
      ((tendsto_sqrt_atTop.comp hN).const_div_atTop (log (2/r))).add (hold_log_sqrt.comp hN)
  have hey : Tendsto (fun n => exp (c * population n ^ 2)) atTop atTop :=
    tendsto_exp_atTop.comp
      (((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hN).const_mul_atTop hc)
  obtain ⟨Y,hY⟩ := eventually_atTop.1 hold_far_log
  filter_upwards [hbound, hN.eventually_ge_atTop r,
    (tendsto_sqrt_atTop.comp hN).eventually_ge_atTop (8/c),
    hlog.eventually (gt_mem_nhds (by positivity : 0 < c/4)),
    hey.eventually_ge_atTop Y] with n hb hn hg hl he
  have hpos := hr.trans_le hn
  obtain ⟨hp,hm'⟩ := hold_far_block hpos hr hc hb (le_of_lt hl) hg
  intro y hy
  have hbase : r / (2*population n) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith only [hr,hn])
  refine hold_far_row (P n) (hm n) (pow_le_one₀ (by positivity) hbase)
    (hs n) ((exp_pos _).trans_le hy) (hY y (he.trans hy)) (hm'.trans ?_)
  have hroot : exp (c * population n ^ 2 / 2) ≤ sqrt y := by
    apply Real.le_sqrt_of_sq_le
    rw [← exp_nat_mul, Nat.cast_ofNat, show 2 * (c * population n ^ 2 / 2) =
      c * population n ^ 2 by ring]
    exact hy
  refine le_trans ?_ (mul_le_mul hroot hp (exp_pos _).le (sqrt_nonneg _))
  rw [← exp_add, exp_le_exp]
  linarith

end ParticleReview.Shrinking
