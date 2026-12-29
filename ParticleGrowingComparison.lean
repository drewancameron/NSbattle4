module

public import ParticleGrowingClock
public import ParticleGrowingDensity
import CenteredClassDrift

/-! # Replacing the discrete center by the continuous record

The bound holds for every time between sequential event time and
batch time. The same population threshold works for all Borel marks
bounded by one common constant. -/

@[expose] public section
noncomputable section
open Filter NestedSampling Set
open scoped Topology
namespace ParticleReview.Growing
variable {d n : ℕ}

theorem abs_center_sub_between_le (M : Model d) (k : Width n) (j : ℕ) {u : ℝ}
    (hu : u ∈ Icc (j * fraction k) (time k j)) {f : Point d → ℝ}
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    |center M k j f - fluidRecordMean M u f| ≤
      (2 * time k j - j * fraction k - u) * C := by
  have hu₀ := (mul_nonneg (Nat.cast_nonneg j) (fraction_pos k).le).trans hu.1
  apply (abs_sub_le _ (fluidRecordMean M (time k j) f) _).trans
  refine (add_le_add (abs_center_sub_fluidRecordMean_le M k j hf hb)
    (abs_fluidRecordMean_time_sub_le M hu₀ hu.2 hf hb)).trans_eq ?_
  ring

theorem scaled_center_gap_uniform (M : Model d) (K : ∀ n, Width n)
    (hw : Tendsto (fun n => (width (K n) : ℝ) / Real.sqrt (population n)) atTop (𝓝 0))
    (H C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ j : ℕ, time (K n) j ≤ H + step (K n) →
      ∀ u ∈ Icc (j * fraction (K n)) (time (K n) j), ∀ f : Point d → ℝ, Measurable f →
        (∀ x, |f x| ≤ C) →
        Real.sqrt (population n) * |center M (K n) j f - fluidRecordMean M u f| < ε := by
  have hpos : 0 < 2 * |C| + 1 := by positivity
  filter_upwards [scaled_time_gap_uniform K hw H (div_pos hε hpos)] with n hn j hj u hu f hf hb
  have h := (lt_div_iff₀ hpos).mp (hn j hj)
  have hgap := sub_nonneg.mpr (sequential_le_time (K n) j)
  rw [abs_of_nonneg hgap, mul_assoc] at h
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    ((abs_center_sub_between_le M (K n) j hu hf hb).trans ?_) (Real.sqrt_nonneg _)) h
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb 0)
  rw [abs_of_nonneg hC]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hu.1) hC, hgap]

end ParticleReview.Growing
