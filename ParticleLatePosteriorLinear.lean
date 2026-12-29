module

public import ParticleLatePosterior

/-! # Linear identities for finite posterior contrasts

At one observation index the score of a linear combination is the
corresponding combination of the scores with observed centering. The
influence marks satisfy the same identity with population centering.
-/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling NestedSampling.EvidenceBounds
namespace ParticleReview.Shrinking
variable {d p : ℕ} (M : Model d) {F : Fin p → Point d → ℝ}

theorem posteriorContrast_bb (hf : ∀ i, BB (F i)) (c : Fin p → ℝ) :
    BB (fun x => ∑ i, c i * F i x) := by
  suffices ∀ s : Finset (Fin p), BB (fun x => ∑ i ∈ s, c i * F i x) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact BB.const _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact ((BB.const (c i)).mul (hf i)).add ih

theorem posteriorMean_sum (hf : ∀ i, BB (F i)) (c : Fin p → ℝ) :
    posteriorMean M (fun x => ∑ i, c i * F i x) = ∑ i, c i * posteriorMean M (F i) := by
  have hi (i) : Integrable (fun x => c i * (M.likelihood x * F i x)) M.prior := by
    have hg := (likelihood M).mul (hf i)
    exact (Integrable.of_bound hg.meas.aestronglyMeasurable hg.bound.choose
      (ae_of_all _ hg.bound.choose_spec)).const_mul _
  simp only [posteriorMean,Finset.mul_sum,mul_left_comm (M.likelihood _) (c _),
    integral_finsetSum _ (fun i _ => hi i),integral_const_mul,← mul_div_assoc,Finset.sum_div]

theorem posteriorInfluence_sum (hf : ∀ i, BB (F i)) (c : Fin p → ℝ) :
    posteriorInfluence M (fun x => ∑ i, c i * F i x) =
      fun x => ∑ i, c i * posteriorInfluence M (F i) x := by
  funext x
  simp only [posteriorInfluence,posteriorMean_sum M hf c,← Finset.sum_sub_distrib,Finset.mul_sum,
    Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem posteriorScore_pair (f g : Point d → ℝ) (a b : ℝ) (n : ℕ)
    (ω : Noise M.toSamplerData n) (k : ℕ) (i : Label n) :
    gridPosteriorScore M (fun x => a * f x + b * g x) n ω k i =
      a * gridPosteriorScore M f n ω k i + b * gridPosteriorScore M g n ω k i := by
  have he : (fun x => M.likelihood x * (a * f x + b * g x)) =
      fun x => a * (M.likelihood x * f x) + b * (M.likelihood x * g x) := by
    funext x
    ring
  unfold gridPosteriorScore gridPosterior
  rw [he,totalScore_linear_pair,gridTotal_linear_pair]
  ring

variable (F)
theorem gridPosteriorScore_sum (c : Fin p → ℝ) (n : ℕ)
    (ω : Noise M.toSamplerData n) (k : ℕ) (i : Label n) :
    gridPosteriorScore M (fun x => ∑ j, c j * F j x) n ω k i =
      ∑ j, c j * gridPosteriorScore M (F j) n ω k i := by
  suffices ∀ s : Finset (Fin p),
      gridPosteriorScore M (fun x => ∑ j ∈ s, c j * F j x) n ω k i =
        ∑ j ∈ s, c j * gridPosteriorScore M (F j) n ω k i from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty,zero_mul,add_zero] using
      posteriorScore_pair M (fun _ => 0) (fun _ => 0) 0 0 n ω k i
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    simpa only [one_mul,ih] using
      posteriorScore_pair M (F j) (fun x => ∑ l ∈ s, c l * F l x) (c j) 1 n ω k i

theorem gridPosteriorVariance_sum (c : Fin p → ℝ) (n : ℕ)
    (ω : Noise M.toSamplerData n) (k : ℕ) :
    gridPosteriorVariance M (fun x => ∑ j, c j * F j x) n ω k =
      (∑ i, (∑ j, c j * gridPosteriorScore M (F j) n ω k i)^2) / population n := by
  simp only [gridPosteriorVariance,gridPosteriorScore_sum]

end ParticleReview.Shrinking
