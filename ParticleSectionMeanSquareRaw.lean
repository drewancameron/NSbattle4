module

public import ParticleSectionMeanSquareLaw

/-! # Raw moments from scaled moments

Two elementary transfers on arbitrary rows of probability spaces.  The first
restores the unscaled statistics from the mean and covariance of their
root-population fluctuations.  The second recovers a limiting covariance from
the limiting variances of two statistics and of their sum. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set Filter Topology
namespace ParticleReview.Growing

/-- Scaled bias and actual covariance of the unscaled statistics, from the mean
and covariance of the root-population fluctuations about deterministic centres. -/
theorem section_raw_moments {A : ℕ → Type} [∀ n, MeasurableSpace (A n)]
    {P : ∀ n, Measure (A n)} [∀ n, IsProbabilityMeasure (P n)]
    {T U : ∀ n, A n → ℝ} {t u C : ℝ}
    (ht : ∀ n, MemLp (T n) 2 (P n)) (hu : ∀ n, MemLp (U n) 2 (P n))
    (hm : Tendsto (fun n => ∫ x, Real.sqrt (population n) * (T n x - t) ∂P n)
      atTop (𝓝 0))
    (hc : Tendsto (fun n => covariance
      (fun x => Real.sqrt (population n) * (T n x - t))
      (fun x => Real.sqrt (population n) * (U n x - u)) (P n)) atTop (𝓝 C)) :
    Tendsto (fun n => Real.sqrt (population n) * ((∫ x, T n x ∂P n) - t))
      atTop (𝓝 0) ∧
    Tendsto (fun n => population n * covariance (T n) (U n) (P n)) atTop (𝓝 C) := by
  have hTi : ∀ n, Integrable (T n) (P n) := fun n => (ht n).integrable (by norm_num)
  have hUi : ∀ n, Integrable (U n) (P n) := fun n => (hu n).integrable (by norm_num)
  refine ⟨?_, ?_⟩
  · refine hm.congr fun n => ?_
    rw [integral_const_mul, integral_sub (hTi n) (integrable_const t)]
    simp
  · refine hc.congr fun n => ?_
    have hp : (0 : ℝ) ≤ population n := by
      unfold population
      positivity
    have hT : covariance (fun x => T n x - t) (fun x => U n x - u) (P n) =
        covariance (T n) (U n) (P n) := by
      have h1 := covariance_sub_const_left (Y := fun x => U n x - u) (hTi n) t
      have h2 := covariance_sub_const_right (X := T n) (hUi n) u
      exact h1.trans h2
    rw [covariance_const_mul_left, covariance_const_mul_right, hT, ← mul_assoc,
      Real.mul_self_sqrt hp]

/-- A limiting covariance from the limiting variances of two statistics and of
their sum. -/
theorem section_variance_cross {A : ℕ → Type} [∀ n, MeasurableSpace (A n)]
    {P : ∀ n, Measure (A n)} [∀ n, IsProbabilityMeasure (P n)]
    {T U : ∀ n, A n → ℝ} {v w C : ℝ}
    (ht : ∀ n, MemLp (T n) 2 (P n)) (hu : ∀ n, MemLp (U n) 2 (P n))
    (hv : Tendsto (fun n => variance (T n) (P n)) atTop (𝓝 v))
    (hw : Tendsto (fun n => variance (U n) (P n)) atTop (𝓝 w))
    (hs : Tendsto (fun n => variance (fun x => T n x + U n x) (P n)) atTop
      (𝓝 (v + w + 2 * C))) :
    Tendsto (fun n => covariance (T n) (U n) (P n)) atTop (𝓝 C) := by
  have h := ((hs.sub hv).sub hw).div_const 2
  have hC : (v + w + 2 * C - v - w) / 2 = C := by ring
  rw [hC] at h
  refine h.congr fun n => ?_
  have ha : variance (fun x => T n x + U n x) (P n) =
      variance (T n) (P n) + 2 * covariance (T n) (U n) (P n) +
        variance (U n) (P n) := variance_add (ht n) (hu n)
  rw [ha]
  ring

end ParticleReview.Growing
