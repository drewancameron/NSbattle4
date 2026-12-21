module

public import ParticleG3Matrix
public import PosteriorStudentization

/-! # G3. Posterior scores from the common founder coordinates

The evidence mark and every signed numerator use the same completed prefix.
The two ratio derivatives use the observed evidence and the observed ratios.
-/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
open scoped BoundedContinuousFunction Matrix
namespace ParticleReview
variable {d p : ℕ} (M : Model d) (f : Fin p → Point d →ᵇ ℝ)

/-- Correct the numerator with the denominator score before taking products. -/
def g3PosteriorScore (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) (i : Fin p)
    (a : Label n) : ℝ :=
  (total M.toSamplerData n ω k)⁻¹ *
    (totalScore (.gaussian M) n k a ω (posteriorMark M f i.succ) -
      completedPosterior M f n ω k i * totalScore (.gaussian M) n k a ω M.likelihood)

/-- Fitted covariance of the root-population posterior errors. -/
def g3PosteriorCov (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    Matrix (Fin p) (Fin p) ℝ :=
  fun i j => (∑ a, g3PosteriorScore M f n ω k i a * g3PosteriorScore M f n ω k j a) /
    population n

theorem g3PosteriorCov_posSemidef (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    (g3PosteriorCov M f n ω k).PosSemidef :=
  founderGram_posSemidef (n := n) (g3PosteriorScore M f n ω k)

/-- Index zero is the evidence contribution. -/
def g3PosteriorMarkCov (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    Matrix (Fin (p+1)) (Fin (p+1)) ℝ :=
  fun i j => (∑ a, totalScore (.gaussian M) n k a ω (posteriorMark M f i) *
    totalScore (.gaussian M) n k a ω (posteriorMark M f j)) / population n

private theorem ratio_gram {n : ℕ} (A : Fin (p+1) → Label n → ℝ) (z : ℝ) (θ : Fin p → ℝ)
    (i j : Fin p) :
    (∑ a, z⁻¹ * (A i.succ a - θ i * A 0 a) * (z⁻¹ * (A j.succ a - θ j * A 0 a))) /
        population n =
      posteriorRatioCov z θ (fun u v => (∑ a, A u a * A v a) / population n) i j := by
  simp only [posteriorRatioCov, ← mul_div_assoc, ← sub_div, ← add_div, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem g3PosteriorCov_eq (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    g3PosteriorCov M f n ω k = fittedPosteriorCov M f n ω k (g3PosteriorMarkCov M f n ω k) := by
  ext i j
  exact ratio_gram (n := n) (fun u a => totalScore (.gaussian M) n k a ω (posteriorMark M f u))
    (total M.toSamplerData n ω k) (completedPosterior M f n ω k) i j

theorem g3PosteriorContrast_eq (a : Fin p → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    posteriorContrastVariance a (g3PosteriorCov M f n ω k) =
      (∑ b, (∑ i, a i * g3PosteriorScore M f n ω k i b)^2) / population n := by
  let F := g3PosteriorScore M f n ω k
  have he (b : Label n) : (∑ i, a i * F i b)^2 =
      ∑ i, ∑ j, a i * (a j * (F i b * F j b)) := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  unfold F at he
  simp only [posteriorContrastVariance, g3PosteriorCov, ← mul_div_assoc, ← Finset.sum_div,
    Finset.mul_sum, he]
  congr 1
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

def g3PosteriorStandardError (a : Fin p → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) : ℝ :=
  Real.sqrt (posteriorContrastVariance a (g3PosteriorCov M f n ω k)) / Real.sqrt (population n)

def g3PosteriorPivot (a : Fin p → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) : ℝ :=
  (∑ i, a i * (completedPosterior M f n ω k i - posteriorExpectation M f i)) /
    g3PosteriorStandardError M f a n ω k

theorem g3PosteriorPivot_of_nonpos (a : Fin p → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n)
    (k : ℕ) (h : posteriorContrastVariance a (g3PosteriorCov M f n ω k) ≤ 0) :
    g3PosteriorPivot M f a n ω k = 0 := by
  simp [g3PosteriorPivot, g3PosteriorStandardError, Real.sqrt_eq_zero_of_nonpos h]

theorem g3PosteriorPivot_eq (a : Fin p → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    g3PosteriorPivot M f a n ω k =
      posteriorContrast a (posteriorErrors M f n ω k) /
        Real.sqrt (posteriorContrastVariance a (g3PosteriorCov M f n ω k)) := by
  rw [g3PosteriorPivot, g3PosteriorStandardError, div_div_eq_mul_div, posteriorContrast_apply,
    Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by dsimp only [posteriorErrors]; ring

end ParticleReview
