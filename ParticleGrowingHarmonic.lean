module

public import ParticleGrowingShift

/-! # The harmonic sum in the ideal order-spacing comparison

The deterministic benchmark in splitting.md §C sums 1/(N-i) over the
width of a batch. The two logarithmic bounds on each term telescope.
This calculation concerns the benchmark itself. Identifying a stochastic
cutoff expectation with the benchmark is a separate question. -/

@[expose] public section
noncomputable section
open Filter NestedSampling
open scoped Topology
namespace ParticleReview.Growing
variable {n : ℕ}

def harmonicStep (k : Width n) : ℝ :=
  ∑ i ∈ Finset.range (width k), 1 / (population n - i)

private theorem log_step_bounds {x : ℝ} (hx : 1 < x) :
    1 / x ≤ Real.log x - Real.log (x-1) ∧
      Real.log x - Real.log (x-1) ≤ 1 / (x-1) := by
  have hp := sub_pos.mpr hx
  have h := zero_lt_one.trans hx
  constructor
  · have hl := Real.log_le_sub_one_of_pos (div_pos hp h)
    rw [Real.log_div hp.ne' h.ne', sub_div, div_self h.ne'] at hl
    linarith only [hl]
  · have hu := Real.log_le_sub_one_of_pos (div_pos h hp)
    rw [Real.log_div h.ne' hp.ne'] at hu
    refine hu.trans_eq ?_
    field_simp
    ring

/-- Upper bound for the gap per batch, valid at every admissible width. -/
theorem harmonicStep_gap (k : Width n) :
    0 ≤ step k - harmonicStep k ∧
      step k - harmonicStep k ≤ fraction k / (1 - fraction k) / population n := by
  have hN : 0 < population n := by unfold population; positivity
  have hK : (width k : ℝ) < population n := (div_lt_one hN).mp (fraction_lt_one k)
  have hd := sub_pos.mpr hK
  have hsurv : 1 - (width k : ℝ) / population n =
      (population n - width k) / population n := by rw [sub_div,div_self hN.ne']
  let L (i : ℕ) := Real.log (population n - i)
  let R (i : ℕ) := 1 / (population n - i)
  have hb i (hi : i ∈ Finset.range (width k)) :
      R i ≤ L i - L (i+1) ∧ L i - L (i+1) ≤ R (i+1) := by
    have hi' : (i:ℝ) + 1 ≤ width k := by exact_mod_cast Finset.mem_range.mp hi
    simp only [R,L,Nat.cast_succ,← sub_sub]
    exact log_step_bounds (by linarith)
  have he : step k = ∑ i ∈ Finset.range (width k), (L i - L (i+1)) := by
    rw [Finset.sum_range_sub' L,step,fraction, hsurv,
      Real.log_div hd.ne' hN.ne']
    simp [L]
  rw [he,harmonicStep]
  constructor
  · exact sub_nonneg.mpr (Finset.sum_le_sum fun i hi => (hb i hi).1)
  · rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i ∈ Finset.range (width k), (R (i+1) - R i) :=
        Finset.sum_le_sum fun i hi => sub_le_sub_right (hb i hi).2 _
      _ = _ := by
        rw [Finset.sum_range_sub R]
        simp only [R,Nat.cast_zero,sub_zero,fraction,hsurv]
        field_simp
        ring

theorem harmonic_time_gap_le (k : Width n) (j : ℕ) :
    0 ≤ time k j - j * harmonicStep k ∧
      time k j - j * harmonicStep k ≤ (j * fraction k) / (1 - fraction k) / population n := by
  rw [time, ← mul_sub]
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (harmonicStep_gap k).1, ?_⟩
  simpa only [mul_div_assoc] using
    mul_le_mul_of_nonneg_left (harmonicStep_gap k).2 (Nat.cast_nonneg (α := ℝ) j)

variable (K : ∀ n, Width n)

/-- A uniform 2H/N bound on the deterministic cumulative difference for
all prefixes through sequential event time H, once p ≤ 1/2. -/
theorem harmonic_time_gap_uniform (hp : Tendsto (fun n => fraction (K n)) atTop (𝓝 0)) (H : ℝ) :
    ∀ᶠ n in atTop, ∀ j : ℕ, j * fraction (K n) ≤ H →
      |time (K n) j - j * harmonicStep (K n)| ≤ 2 * H / population n := by
  filter_upwards [hp.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with n hn j hj
  obtain ⟨hl,hu⟩ := harmonic_time_gap_le (K n) j
  rw [abs_of_nonneg hl]
  refine hu.trans (div_le_div_of_nonneg_right ?_ (by unfold population; positivity))
  have hH := (mul_nonneg (Nat.cast_nonneg _) (fraction_pos (K n)).le).trans hj
  rw [div_le_iff₀ (sub_pos.mpr (fraction_lt_one _))]
  nlinarith

theorem scaled_harmonic_time_gap {t : ℝ}
    (hp : Tendsto (fun n => fraction (K n)) atTop (𝓝 0))
    (J : ℕ → ℕ) (hJ : Tendsto (fun n => J n * fraction (K n)) atTop (𝓝 t)) :
    Tendsto (fun n => Real.sqrt (population n) *
      (time (K n) (J n) - J n * harmonicStep (K n))) atTop (𝓝 0) := by
  have h := (hJ.div (hp.const_sub 1) (by norm_num)).div_atTop
    (Real.tendsto_sqrt_atTop.comp population_tendsto)
  refine squeeze_zero (fun n => mul_nonneg (Real.sqrt_nonneg _)
    (harmonic_time_gap_le (K n) (J n)).1) (fun n => ?_) h
  apply (mul_le_mul_of_nonneg_left (harmonic_time_gap_le (K n) (J n)).2 (Real.sqrt_nonneg _)).trans_eq
  simp only [Function.comp_apply, Pi.div_apply]
  have hN : 0 < population n := by unfold population; positivity
  field_simp
  rw [Real.sq_sqrt hN.le]
  ring

theorem scaled_harmonic_shift {c t : ℝ}
    (hw : Tendsto (fun n => (width (K n) : ℝ) / Real.sqrt (population n)) atTop (𝓝 c))
    (J : ℕ → ℕ) (hJ : Tendsto (fun n => J n * fraction (K n)) atTop (𝓝 t)) :
    Tendsto (fun n => Real.sqrt (population n) *
      (J n * harmonicStep (K n) - J n * fraction (K n))) atTop (𝓝 (t*c/2)) := by
  have h := (scaled_time_gap_limit K hw J hJ).sub
    (scaled_harmonic_time_gap K (fraction_tendsto K hw) J hJ)
  rw [sub_zero] at h
  exact h.congr fun n => by ring

theorem scaled_harmonic_shift_diverges {t : ℝ} (ht : 0 < t)
    (hp : Tendsto (fun n => fraction (K n)) atTop (𝓝 0))
    (hw : Tendsto (fun n => (width (K n) : ℝ) / Real.sqrt (population n)) atTop atTop)
    (J : ℕ → ℕ) (hJ : Tendsto (fun n => J n * fraction (K n)) atTop (𝓝 t)) :
    Tendsto (fun n => Real.sqrt (population n) *
      (J n * harmonicStep (K n) - J n * fraction (K n))) atTop atTop := by
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [(scaled_time_gap_diverges K ht hp hw J hJ).eventually_ge_atTop (a+1),
    (scaled_harmonic_time_gap K hp J hJ).eventually_lt_const zero_lt_one] with n hg hh
  linarith only [hg,hh]

end ParticleReview.Growing
