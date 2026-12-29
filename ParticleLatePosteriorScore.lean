module

public import ParticleLatePosteriorMark

/-! # G3 scores for a bounded Borel posterior contrast

All scores use the same index and founder labels. Centering and division
both use the reported totals. A pathwise polarization reduces the fit to
three single-mark Grams with fixed deterministic marks.
-/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d}

theorem totalScore_linear_pair (S : RefreshSchedule M) (n k : ℕ) (i : Label n)
    (ω : Noise M.toSamplerData n) (g h : Point d → ℝ) (a b : ℝ) :
    totalScore S n k i ω (fun x => a * g x + b * h x) =
      a * totalScore S n k i ω g + b * totalScore S n k i ω h := by
  have hd (w : ℝ) (x : Point d) : w * (a * g x + b * h x) = a * (w * g x) + b * (w * h x) := by
    ring
  have hs (j : ℕ) : survivorMean S n j ω (fun x => a * g x + b * h x) =
      a * survivorMean S n j ω g + b * survivorMean S n j ω h := by
    simp only [survivorMean,Finset.sum_add_distrib,← Finset.mul_sum]
    ring
  have ht (j : ℕ) (y : ℝ) :
      (a * survivorMean S n j ω g + b * survivorMean S n j ω h) * y =
      a * (survivorMean S n j ω g * y) + b * (survivorMean S n j ω h * y) := by ring
  simp only [totalScore,hs,ht,familyTotal,familyLive,RefreshSchedule.liveMean,hd,
    Finset.sum_add_distrib,← Finset.mul_sum]
  ring

variable (M) (f : Point d → ℝ)

/-- Score of the ratio with both coefficients computed at the observed index. -/
def gridPosteriorScore (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) (i : Label n) : ℝ :=
  (totalScore (.gaussian M) n k i ω (fun x => M.likelihood x * f x) -
    gridPosterior (.gaussian M) f n ω k * totalScore (.gaussian M) n k i ω M.likelihood) /
      gridTotal (.gaussian M) M.likelihood n ω k

/-- Variance on the root-population scale. Divide by the population for
the estimated variance of the reported posterior mean. -/
def gridPosteriorVariance (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) : ℝ :=
  (∑ i, (gridPosteriorScore M f n ω k i)^2) / population n

theorem gridPosteriorVariance_nonneg (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    0 ≤ gridPosteriorVariance M f n ω k := by
  unfold gridPosteriorVariance population
  positivity

theorem gridPosteriorScore_eq (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) (i : Label n) :
    let z := gridTotal (.gaussian M) M.likelihood n ω k
    gridPosteriorScore M f n ω k i =
      M.evidence * z⁻¹ * totalScore (.gaussian M) n k i ω (posteriorInfluence M f) +
      (posteriorMean M f - gridPosterior (.gaussian M) f n ω k) * z⁻¹ *
        totalScore (.gaussian M) n k i ω M.likelihood := by
  intro z
  have hZ : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  have he : (fun x => M.likelihood x * f x) = fun x =>
      M.evidence * posteriorInfluence M f x + posteriorMean M f * M.likelihood x := by
    funext x
    rw [posteriorInfluence,mul_div_cancel₀ _ hZ.ne']
    ring
  rw [gridPosteriorScore,he,totalScore_linear_pair]
  unfold z
  ring

private theorem polarize {ι : Type*} [Fintype ι] (X Y : ι → ℝ) (a b N : ℝ) :
    (∑ i, (a * X i + b * Y i)^2) / N =
      a*a*((∑ i, X i * X i) / N) + b*b*((∑ i, Y i * Y i) / N) +
        a*b*((∑ i, (X i + Y i) * (X i + Y i)) / N -
        (∑ i, X i * X i) / N - (∑ i, Y i * Y i) / N) := by
  simp only [← mul_div_assoc,← sub_div,← add_div,Finset.mul_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem gridPosteriorVariance_eq (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    let z := gridTotal (.gaussian M) M.likelihood n ω k
    let a := M.evidence * z⁻¹
    let b := (posteriorMean M f - gridPosterior (.gaussian M) f n ω k) * z⁻¹
    let g := posteriorInfluence M f
    let V := fun h => lateCov (.gaussian M) h h n ω k k
    gridPosteriorVariance M f n ω k =
      a*a*V g + b*b*V M.likelihood +
        a*b*(V (fun x => g x + M.likelihood x) - V g - V M.likelihood) := by
  intro z a b g V
  have he (i : Label n) : totalScore (.gaussian M) n k i ω (fun x => g x + M.likelihood x) =
      totalScore (.gaussian M) n k i ω g + totalScore (.gaussian M) n k i ω M.likelihood := by
    simpa only [one_mul] using totalScore_linear_pair (.gaussian M) n k i ω g M.likelihood 1 1
  simp only [gridPosteriorVariance,gridPosteriorScore_eq,V,lateCov,he]
  exact polarize (fun i => totalScore (.gaussian M) n k i ω g)
    (fun i => totalScore (.gaussian M) n k i ω M.likelihood) a b (population n)

end ParticleReview.Shrinking
