module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Integer moments from a geometric tail on blocks -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
namespace ParticleReview.Shrinking

/-- A geometric bound at multiples of a fixed block length suffices
for every finite integer moment. The block length can depend on the row. -/
theorem time_hold_moment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℕ} (hm : Measurable X)
    (m : ℕ) {r : ℝ} (hr : r ∈ Ico (0:ℝ) 1)
    (hs : ∀ j : ℕ, P.real {ω | j*m < X ω} ≤ r^j) (p : ℕ) :
    MemLp (fun ω => (X ω : ℝ)) p P := by
  have hmeas : Measurable (fun ω => (X ω : ℝ)) := (measurable_of_countable (fun j : ℕ => (j : ℝ))).comp hm
  by_cases hp : p = 0
  · rw [hp,Nat.cast_zero,memLp_zero_iff_aestronglyMeasurable]
    exact hmeas.aestronglyMeasurable
  rw [← integrable_norm_rpow_iff hmeas.aestronglyMeasurable
    (Nat.cast_ne_zero.mpr hp) (by simp)]
  simp only [ENNReal.toReal_natCast,Real.rpow_natCast]
  let f := fun ω => ‖(X ω : ℝ)‖^p
  let s := fun j : ℕ => {ω | X ω / (m+1) = j}
  have hall : ⋃ j, s j = univ := by ext; simp [s]
  have hb (j : ℕ) (ω : Ω) (hω : ω ∈ s j) :
      ‖f ω‖ ≤ (((j:ℝ)+1)*(m+1))^p := by
    have hj : X ω / (m+1) < j+1 := Nat.lt_succ_of_le (le_of_eq hω)
    have hx := (Nat.div_lt_iff_lt_mul (Nat.succ_pos m)).mp hj
    simp only [f,norm_pow,Real.norm_natCast]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hx.le) p
  have hi (j : ℕ) : IntegrableOn f (s j) P := by
    have hmj : MeasurableSet (s j) :=
      (measurable_of_countable (fun q : ℕ => q / (m+1)) |>.comp hm) (measurableSet_singleton j)
    exact IntegrableOn.of_bound (measure_lt_top _ _) (by unfold f; fun_prop) _
      (ae_restrict_of_forall_mem hmj (hb j))
  have hg := summable_pow_mul_geometric_of_norm_lt_one p
    (show ‖r‖ < 1 by rw [Real.norm_eq_abs,abs_of_nonneg hr.1]; exact hr.2)
  have hsum : Summable (fun j => ∫ ω in s j, ‖f ω‖ ∂P) := by
    refine Summable.of_norm_bounded_eventually_nat (hg.mul_left ((2*((m:ℝ)+1))^p)) ?_
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hprob : P.real (s j) ≤ r^j := by
      refine (measureReal_mono ?_).trans (hs j)
      intro ω hω
      have hx : j*(m+1) ≤ X ω := (Nat.le_div_iff_mul_le (Nat.succ_pos m)).mp
        (le_of_eq (Eq.symm hω))
      rw [Nat.mul_succ] at hx
      exact show j*m < X ω by omega
    have hle : ((j:ℝ)+1)*(m+1) ≤ 2*((m:ℝ)+1)*j := by
      have h : 1 ≤ (j:ℝ) := by exact_mod_cast hj
      nlinarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (m:ℝ)+1 by positivity)]
    refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
      (fun ω hω => by rw [norm_norm]; exact hb j ω hω)).trans ?_
    rw [← mul_assoc,← mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hle p) hprob
      measureReal_nonneg (by positivity)
  simpa only [hall,integrableOn_univ] using integrableOn_iUnion_of_summable_integral_norm hi hsum

end ParticleReview.Shrinking
