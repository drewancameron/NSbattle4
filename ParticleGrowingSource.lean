module

public import ParticleGrowingInnovation
public import ParticleGrowingDrift
public import Mathlib.Probability.Moments.Variance

/-! # The grid equation with one innovation per child

The G2T.19 birth bracket has K equal predictable terms per batch.
The prior contribution enters the source and G3.12 proxy once. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Growing
variable {d n : ℕ} {M : Model d} (S : RefreshSchedule M) (k : Width n)

def sourceNumerator (f : Point d → ℝ) (j : ℕ) (ω : Noise M k) : ℝ :=
  (∑ i : Label n, (f (ω.1 i) - ∫ z, f z ∂M.prior)) +
    ∑ l ∈ Finset.range j, ∑ a, innovation S k l a f ω

def sourceVarianceProxy (J : ℕ) (g : Point d → ℝ) (ω : Noise M k) : ℝ :=
  variance g M.prior + (∑ l ∈ Finset.range J,
    (width k : ℝ) * birthPredictableCov S k l g g ω) / population n

theorem measurable_sourceNumerator {f : Point d → ℝ} (hf : Measurable f) (j : ℕ) :
    Measurable (sourceNumerator S k f j) :=
  (Finset.measurable_fun_sum _ fun i _ => (hf.comp ((measurable_pi_apply i).comp
    measurable_fst)).sub measurable_const).add (Finset.measurable_fun_sum _ fun l _ =>
      Finset.measurable_fun_sum _ fun i _ => measurable_innovation S k l i hf)

/-- In the discrete grid equation the drift weight is exactly K/N. -/
theorem centeredRecord_eq_source_add_drift (ω : Noise M k) (j : ℕ) (f : Point d → ℝ) :
    centeredRecord S k ω j f = sourceNumerator S k f j ω / Real.sqrt (population n) +
      fraction k * ∑ l ∈ Finset.range j, predictiveDrift S k ω l f := by
  have hN : 0 < population n := by unfold population; positivity
  have hs := Real.sqrt_pos.mpr hN
  induction j with
  | zero =>
    simp only [centeredRecord, recordMean, center, sourceNumerator, Finset.range_zero,
      Finset.sum_empty, add_zero, mul_zero, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Label, Fintype.card_fin, nsmul_eq_mul]
    rw [show (↑(n+2 : ℕ) : ℝ) = population n by simp [population]]
    field_simp
    rw [Real.sq_sqrt hN.le]
  | succ j ih =>
    have he : sourceNumerator S k f (j+1) ω =
        sourceNumerator S k f j ω + ∑ a, innovation S k j a f ω := by
      rw [sourceNumerator, sourceNumerator, Finset.sum_range_succ]
      exact (add_assoc ..).symm
    rw [he, Finset.sum_range_succ, mul_add, add_div, add_right_comm, ← add_assoc, ← ih]
    rw [centeredRecord, centeredRecord, recordMean_succ, center_succ, predictiveDrift,
      fraction]
    simp only [innovation, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Slot, width, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    rw [Real.sq_sqrt hN.le]
    ring

end ParticleReview.Growing
