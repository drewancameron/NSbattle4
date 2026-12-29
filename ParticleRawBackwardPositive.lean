module

public import ParticleRawBackward
public import XiCovariance
public import FluidTrim

/-! # Positivity of the raw record covariance

G2T.39–40 for the raw oracle covariance. The initial term is a covariance
under the prior. At each positive birth time the integrand is a covariance
under the strict live law, with the coefficient of every expired test set
to zero. Times and bounded Borel tests may repeat. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
open scoped ENNReal
namespace ParticleReview
variable {d : ℕ} {κ : ℝ}

private def rawLiveLaw (M : Model d) (s : ℝ) : Measure (Point d) :=
  ENNReal.ofReal (r s)⁻¹ • M.prior.restrict {x | M.mass x < r s}

private theorem integral_rawLiveLaw (M : Model d) (s : ℝ) (f : Point d → ℝ) :
    ∫ x, f x ∂rawLiveLaw M s = fluidLiveMean M s f := by
  rw [rawLiveLaw, integral_smul_measure, fluidLiveMean_eq_setIntegral,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (show 0 ≤ r s from (Real.exp_pos _).le)),
    smul_eq_mul, div_eq_inv_mul]

private theorem rawLiveLaw_probability (M : Model d) {s : ℝ} (hs : 0 ≤ s) :
    IsProbabilityMeasure (rawLiveLaw M s) := by
  have h := (integral_rawLiveLaw M s (fun _ => 1)).trans (fluidLiveMean_one M hs)
  rw [integral_const, smul_eq_mul, mul_one, measureReal_def] at h
  have hfin : rawLiveLaw M s univ ≠ ⊤ := fun ht => by simp [ht] at h
  exact ⟨by simpa [ENNReal.ofReal_toReal hfin] using congrArg ENNReal.ofReal h⟩

variable (M : Model d)

/-- One bound for every nonnegative starting time, before or after the
terminal time. -/
theorem abs_rawBackward_le (hκ : 0 < κ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    {f : Point d → ℝ} {L : ℝ} (hb : ∀ x, |f x| ≤ L) (x : Point d) :
    |rawBackward M κ s t f x| ≤ L * Real.exp (2*t) := by
  have hL : 0 ≤ L := (abs_nonneg _).trans (hb x)
  rcases le_total s t with hst | hst
  · refine (abs_rawBackward_le_exp M hκ hs hst hb x).trans ?_
    gcongr
    linarith
  · rw [rawBackward_eq_of_le M κ hst]
    exact (hb x).trans (le_mul_of_one_le_right hL (Real.one_le_exp (by positivity)))

/-- The exact `xi_positive_semidefinite` field of
`AdaptiveTarget.CovarianceRegular M κ F H`. -/
theorem rawXiCov_positive_semidefinite (hκ : 0 < κ) (H : ℝ) :
    ∀ (k : ℕ) (t : Fin k → Icc (0 : ℝ) H) (f : Fin k → Point d → ℝ) (a : Fin k → ℝ),
    (∀ i, Measurable (f i)) → (∀ i, ∃ C : ℝ, ∀ x, |f i x| ≤ C) →
    0 ≤ ∑ i, ∑ j, a i * a j * rawXiCov M κ (t i) (f i) (t j) (f j) := by
  classical
  intro k t f a hf bf
  let U s i := rawBackward M κ s (t i) (f i)
  have hL (s : ℝ) (hs : 0 ≤ s) (i : Fin k) (μ : Measure (Point d)) [IsFiniteMeasure μ] :
      MemLp (U s i) 2 μ := by
    obtain ⟨B,hB⟩ := bf i
    exact MemLp.of_bound (measurable_rawBackward M hκ hs _ (hf i) (bf i)).aestronglyMeasurable _
      (ae_of_all _ (abs_rawBackward_le M hκ hs (t i).2.1 hB))
  let P i j := testCov (fun h => ∫ x, h x ∂M.prior) (U 0 i) (U 0 j)
  let B i j s := testCov (fluidLiveMean M s) (U s i) (U s j)
  let J (i j : Fin k) := Ioo 0 (min (t i : ℝ) (t j))
  let K i j := (J i j).indicator (B i j)
  have hK (i j) : Integrable (K i j) := (rawBirthCov_integrableOn M hκ H (t i) (t i).2
    (t j) (t j).2 (f i) (f j) (hf i) (hf j) (bf i) (bf j)).integrable_indicator measurableSet_Ioo
  have he (i j) : rawXiCov M κ (t i) (f i) (t j) (f j) = P i j + ∫ s, K i j s := by
    dsimp only [K]
    rw [integral_indicator measurableSet_Ioo]
    rfl
  have hprior := testCov_sum_nonneg M.prior (U 0) a (fun i => hL 0 le_rfl i M.prior)
  have htime (s : ℝ) : 0 ≤ ∑ i, ∑ j, a i * a j * K i j s := by
    by_cases hs : 0 < s
    · let := rawLiveLaw_probability M hs.le
      let b (i : Fin k) := if s < t i then a i else 0
      have h := testCov_sum_nonneg (rawLiveLaw M s) (U s) b (fun i => hL s hs.le i _)
      convert h using 1
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases hi : s < t i <;> by_cases hj : s < t j <;>
        simp [K, J, B, b, mem_Ioo, hs, lt_min_iff, hi, hj, testCov, integral_rawLiveLaw]
    · simp [K, J, mem_Ioo, hs]
  have hbirth : 0 ≤ ∫ s, ∑ i, ∑ j, a i * a j * K i j s := integral_nonneg htime
  have hsum : (∫ s, ∑ i, ∑ j, a i * a j * K i j s) =
      ∑ i, ∑ j, a i * a j * ∫ s, K i j s := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => (hK i j).const_mul _)]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => (hK i j).const_mul _)]
    simp only [integral_const_mul]
  rw [hsum] at hbirth
  simpa only [he, mul_add, Finset.sum_add_distrib, P] using add_nonneg hprior hbirth

/-- Any single bounded Borel coordinate has nonnegative raw variance. -/
theorem rawXiCov_self_nonneg (hκ : 0 < κ) {t : ℝ} (ht : 0 ≤ t)
    {f : Point d → ℝ} (hf : Measurable f) (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    0 ≤ rawXiCov M κ t f t f := by
  simpa using rawXiCov_positive_semidefinite M hκ t 1 (fun _ => ⟨t, ht, le_rfl⟩)
    (fun _ => f) (fun _ => 1) (fun _ => hf) (fun _ => bf)

end ParticleReview
