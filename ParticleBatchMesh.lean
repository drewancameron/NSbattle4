module

public import ParticleBatchClock
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Right endpoint quadrature for two-death batches

The mesh has width Δ and the summands have weight p. On full cells the
integrand is multiplied by p/Δ. The unfinished final cell is omitted. -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set NestedSampling
open scoped Topology
namespace ParticleReview.Batch

def completed (n : ℕ) (u : ℝ) : ℕ := ⌊u / step n⌋₊

theorem completed_mono (n : ℕ) : Monotone (completed n) :=
  fun _ _ h => Nat.floor_mono (div_le_div_of_nonneg_right h (step_pos n).le)

theorem completed_time (n j : ℕ) : completed n (time n j) = j := by
  rw [completed, time, mul_div_cancel_right₀ _ (step_pos n).ne', Nat.floor_natCast]

theorem time_completed_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : time n (completed n t) ≤ t :=
  (le_div_iff₀ (step_pos n)).mp (Nat.floor_le (div_nonneg ht (step_pos n).le))

theorem lt_time_completed_succ (n : ℕ) (t : ℝ) : t < time n (completed n t + 1) := by
  rw [time, Nat.cast_succ, ← div_lt_iff₀ (step_pos n)]
  exact Nat.lt_floor_add_one _

theorem time_succ_le_of_lt_completed (n : ℕ) {j : ℕ} {t : ℝ}
    (hj : j < completed n t) : time n (j+1) ≤ t := by
  have ht : 0 ≤ t := by
    by_contra! h
    rw [completed, Nat.floor_eq_zero.mpr ((div_neg_of_neg_of_pos h (step_pos n)).trans
      zero_lt_one)] at hj
    exact Nat.not_lt_zero _ hj
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (step_pos n).le).trans
    (time_completed_le n ht)

theorem completed_le_mul (n : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    (completed n H : ℝ) ≤ population (n+1) * H := by
  have hN : 0 < population (n+1) := by unfold population; positivity
  have h := (sequential_le_time n (completed n H)).trans (time_completed_le n hH)
  rw [fraction, ← mul_div_assoc, div_le_iff₀ hN] at h
  linarith [Nat.cast_nonneg (α := ℝ) (completed n H)]

theorem completed_le_ceiling (n : ℕ) {t H : ℝ} (ht : t ∈ Icc 0 H) :
    completed n t ≤ ⌈population (n+1)*H⌉₊ :=
  (completed_mono n ht.2).trans (Nat.cast_le (α := ℝ) |>.mp
    ((completed_le_mul n (ht.1.trans ht.2)).trans (Nat.le_ceil _)))

private theorem mesh_bound (n : ℕ) {H t : ℝ} (ht : t ∈ Icc 0 H)
    {v : ℝ → ℝ} (hv : ContinuousOn v (Icc 0 H))
    {C η : ℝ} (hC : 0 ≤ C) (hη : 0 ≤ η) (hb : ∀ s ∈ Icc 0 H, |v s| ≤ C)
    (hcell : ∀ b ∈ Icc 0 H, ∀ s ∈ Icc 0 b, b - s ≤ step n →
      |fraction n / step n * v b - v s| ≤ η) :
    |fraction n * ∑ j ∈ Finset.range (completed n t), v (time n (j+1)) -
      ∫ s in 0..t, v s| ≤ η * H + C * step n := by
  let k := completed n t
  have hl : time n k ≤ t := time_completed_le n ht.1
  have hr : t - time n k < step n := by
    have h := lt_time_completed_succ n t
    rw [time_succ] at h
    exact sub_lt_iff_lt_add'.mpr h
  have hi {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb' : b ≤ t) :
      IntervalIntegrable v volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab (hv.mono (Icc_subset_Icc ha (hb'.trans ht.2)))
  have hstep (j : ℕ) : time n j ≤ time n (j+1) := by
    rw [time_succ]
    exact le_add_of_nonneg_right (step_pos n).le
  have hfull (j : ℕ) (hj : j < k) := hi (time_nonneg n j) (hstep j)
    (time_succ_le_of_lt_completed n hj)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hfull
  rw [show time n 0 = 0 by simp [time]] at hsum
  refine (abs_sub_le _ (∫ s in (0:ℝ)..time n k, v s) _).trans (add_le_add ?_ ?_)
  · rw [← hsum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    calc
      _ ≤ ∑ _j ∈ Finset.range k, η * step n := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := Finset.mem_range.mp hj
        let c := fraction n / step n * v (time n (j+1))
        have he : fraction n * v (time n (j+1)) =
            ∫ _s in time n j..time n (j+1), c := by
          rw [intervalIntegral.integral_const, smul_eq_mul, time_succ, add_sub_cancel_left]
          unfold c
          rw [time_succ, ← mul_assoc, mul_div_cancel₀ _ (step_pos n).ne']
        rw [he, ← intervalIntegral.integral_sub intervalIntegrable_const (hfull j hj'),
          ← Real.norm_eq_abs]
        apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := η) ?_).trans_eq
        · rw [time_succ, add_sub_cancel_left, abs_of_pos (step_pos n)]
        intro s hs
        rw [uIoc_of_le (hstep j)] at hs
        rw [Real.norm_eq_abs]
        refine hcell _ ⟨time_nonneg n _, (time_succ_le_of_lt_completed n hj').trans ht.2⟩
          s ⟨(time_nonneg n j).trans hs.1.le, hs.2⟩ ?_
        rw [time_succ]
        linarith [hs.1]
      _ = η * time n k := by simp [time, nsmul_eq_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hl.trans ht.2) hη
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hi le_rfl (time_nonneg n k) hl)
      (hi (time_nonneg n k) hl le_rfl), sub_add_cancel_left, abs_neg, ← Real.norm_eq_abs]
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) ?_).trans
    · rw [abs_of_nonneg (sub_nonneg.mpr hl)]
      exact mul_le_mul_of_nonneg_left hr.le hC
    intro s hs
    rw [uIoc_of_le hl] at hs
    exact hb _ ⟨(time_nonneg n k).trans hs.1.le, hs.2.trans ht.2⟩

/-- Uniform right endpoint quadrature with weight p through every completed batch. -/
theorem mesh_uniform {H : ℝ} (hH : 0 ≤ H) {v : ℝ → ℝ} (hv : ContinuousOn v (Icc 0 H))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc 0 H,
      |fraction n * ∑ j ∈ Finset.range (completed n t), v (time n (j+1)) -
        ∫ s in 0..t, v s| < ε := by
  obtain ⟨C,hb⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb 0 ⟨le_rfl,hH⟩)
  let η := ε / (2*H+1)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hv) η hη
  have hratio := (fraction_div_step_tendsto.sub_const 1).abs.mul_const C
  have htail := step_tendsto.const_mul C
  rw [sub_self, abs_zero, zero_mul] at hratio
  rw [mul_zero] at htail
  filter_upwards [step_tendsto.eventually_lt_const hδ, hratio.eventually_lt_const hη,
    htail.eventually_lt_const hη] with n hn hr hc t ht
  refine lt_of_le_of_lt (mesh_bound n ht hv hC (by positivity : 0 ≤ 2*η) hb ?_) ?_
  swap
  · have he : η * (2*H+1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  intro b hB s hs hgap
  have hm := hmod b hB s ⟨hs.1,hs.2.trans hB.2⟩ (by
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hs.2)]
    exact hgap.trans_lt hn)
  rw [Real.dist_eq] at hm
  refine (abs_sub_le _ (v b) _).trans ?_
  rw [← sub_one_mul, abs_mul, two_mul]
  exact add_le_add ((mul_le_mul_of_nonneg_left (hb b hB) (abs_nonneg _)).trans hr.le) hm.le

end ParticleReview.Batch
