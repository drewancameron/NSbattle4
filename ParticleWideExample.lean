module

public import ParticleWideBase

/-! # Two explicit batch schedules on opposite sides of the root scale

The first takes one plus the integer square root of the row index.
The second multiplies the integer square and fourth roots before
adding one. Both start with a single deletion at population two. -/

@[expose] public section
noncomputable section
open Filter NestedSampling Real
open scoped Topology
namespace ParticleReview.Growing.Wide

/-- The width is asymptotic to √N. -/
def critical (n : ℕ) : Width n :=
  ⟨n.sqrt, Nat.lt_succ_of_le (Nat.sqrt_le_self n)⟩

/-- The width has order N^(3/4) and is less than N on every row. -/
def supercritical (n : ℕ) : Width n :=
  ⟨n.sqrt * n.sqrt.sqrt, Nat.lt_succ_of_le
    ((Nat.mul_le_mul_left _ (Nat.sqrt_le_self _)).trans (Nat.sqrt_le n))⟩

private theorem sqrt_le (n : ℕ) : (n.sqrt : ℝ) ≤ sqrt n :=
  Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le n)

private theorem sqrt_ratio :
    Tendsto (fun n : ℕ => (n.sqrt : ℝ) / sqrt (population n)) atTop (𝓝 1) := by
  have h := ((tendsto_sqrt_atTop.comp population_tendsto).const_div_atTop (2:ℝ)).const_sub 1
  rw [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds (fun n => ?_) (fun n => ?_)
  · have hu : 0 < sqrt (population n) := by unfold population; positivity
    have hu' : sqrt (population n) ≤ n.sqrt + (2:ℝ) := by
      have hn : (n:ℝ) < ((n.sqrt:ℝ)+1)^2 := by exact_mod_cast Nat.lt_succ_sqrt' n
      apply Real.sqrt_le_iff.mpr
      unfold population
      exact ⟨by positivity, by nlinarith [Nat.cast_nonneg (α := ℝ) n.sqrt]⟩
    change 1 - 2 / sqrt (population n) ≤ _
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hu, one_mul]
    exact hu'
  · exact (div_le_one (by unfold population; positivity)).mpr
      ((sqrt_le n).trans (Real.sqrt_le_sqrt (by unfold population; linarith)))

/-- The integer rounding has no effect on the root-scale limit. -/
theorem critical_limit :
    Tendsto (fun n => (width (critical n) : ℝ) / sqrt (population n)) atTop (𝓝 1) := by
  have h := sqrt_ratio.add ((tendsto_sqrt_atTop.comp population_tendsto).const_div_atTop (1:ℝ))
  simpa only [width,critical,Nat.cast_add,Nat.cast_one,add_div,add_zero,Function.comp_apply] using h

theorem critical_rootBound : RootBound critical := RootBound.of_tendsto critical_limit

private theorem fourth_ratio :
    Tendsto (fun n : ℕ => (n.sqrt.sqrt : ℝ) / sqrt (population n)) atTop (𝓝 0) := by
  have h := tendsto_sqrt_atTop.comp (tendsto_sqrt_atTop.comp population_tendsto)
  refine squeeze_zero (fun _ => by positivity) (fun n => ?_) (h.const_div_atTop 1)
  have hu : 0 < sqrt (population n) := by unfold population; positivity
  have hv := Real.sqrt_pos.mpr hu
  have hi : (n.sqrt.sqrt : ℝ) ≤ sqrt (sqrt (population n)) :=
    (sqrt_le _).trans (Real.sqrt_le_sqrt ((sqrt_le n).trans
      (Real.sqrt_le_sqrt (by unfold population; linarith))))
  simp only [Function.comp_apply]
  rw [div_le_div_iff₀ hu hv, one_mul]
  exact (mul_le_mul_of_nonneg_right hi hv.le).trans_eq (Real.mul_self_sqrt hu.le)

/-- Even on the wider schedule each frozen pool loses a vanishing fraction. -/
theorem supercritical_fraction :
    Tendsto (fun n => fraction (supercritical n)) atTop (𝓝 0) := by
  have h := (sqrt_ratio.mul fourth_ratio).add (population_tendsto.const_div_atTop (1:ℝ))
  rw [mul_zero, add_zero] at h
  refine h.congr fun n => ?_
  simp only [fraction, supercritical, width, Nat.cast_add, Nat.cast_mul, Nat.cast_one, add_div,
    div_mul_div_comm, Real.mul_self_sqrt (show 0 ≤ population n by unfold population; positivity)]

/-- The same widths divided by √N tend to infinity. -/
theorem supercritical_diverges :
    Tendsto (fun n => (width (supercritical n) : ℝ) / sqrt (population n)) atTop atTop := by
  have ht : Tendsto (fun n : ℕ => n.sqrt.sqrt) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [eventually_ge_atTop (b*b*(b*b))] with n hn
    exact Nat.le_sqrt.mpr (Nat.le_sqrt.mpr hn)
  have h := sqrt_ratio.pos_mul_atTop zero_lt_one
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp ht)
  refine tendsto_atTop_mono (fun n => ?_) h
  simp only [width, supercritical, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Function.comp_apply,
    div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sqrt_nonneg _)

theorem supercritical_unbounded : ¬ RootBound supercritical := by
  rintro ⟨C,hC⟩
  obtain ⟨_,hle,hlt⟩ := (hC.and (supercritical_diverges.eventually (eventually_gt_atTop C))).exists
  exact hlt.not_ge hle

end ParticleReview.Growing.Wide
