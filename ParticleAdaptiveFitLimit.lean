module

public import ParticleAdaptiveFitContinuity
public import ParticleAdaptiveBand
public import ParticleAdaptiveSurvivor

/-! # Target A. Uniform consistency of the clipped survivor fit

The tolerance is shared by the finitely many first and second moments.
Each exceptional event includes every k through ⌊NH⌋ on a single row.
The covariance used at birth k+1 is compared at k/N, including k=0. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
open scoped MatrixOrder Matrix.Norms.L2Operator
namespace ParticleReview
variable {d : ℕ}

namespace AdaptiveRule
variable {M : Model d} (S : AdaptiveRule M)

theorem measurable_clippedMatrix (c C κ : ℝ) (n k : ℕ) :
    Measurable (fun ω : Noise M.toSamplerData n =>
      clippedMatrix M c C κ k (S.live n ω k) (ω.2 k).1) := by
  simp_rw [S.clippedMatrix_eq_fitFromMoments]
  exact (continuous_fitFromMoments c C κ).measurable.comp
    (measurable_const.prodMk (Measurable.of_eval fun a =>
      S.measurable_survivorMean n k (measurable_fitTest a)))

theorem measurableSet_clippedMatrix_error (c C κ H ε : ℝ) (n : ℕ) :
    MeasurableSet {ω : Noise M.toSamplerData n | ∃ k ≤ completed n H,
      ε < ‖clippedMatrix M c C κ k (S.live n ω k) (ω.2 k).1 -
        oracleFit M c C κ ((k:ℝ)/population n)‖} := by
  simp only [ofPred_exists]
  apply MeasurableSet.iUnion
  intro k
  by_cases hk : k ≤ completed n H
  · simp only [hk,true_and]
    exact measurableSet_lt measurable_const ((S.measurable_clippedMatrix c C κ n k).sub_const _).norm
  · simp [hk]

/-- Evaluate the fit on any row controlled by the given family and envelope. -/
theorem clippedMatrix_consistent {P : Type} (W : WalkFamily M P) {H : ℝ} (E : S.Envelope H)
    (hsel : S.Selects W H) (hH : 0 ≤ H) (c C κ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω | ∃ k ≤ completed n H,
      ε < ‖clippedMatrix M c C κ k (S.live n ω k) (ω.2 k).1 -
        oracleFit M c C κ ((k:ℝ)/population n)‖}) atTop (𝓝 0) := by
  obtain ⟨δ,hδ,hfitδ⟩ := fitFromMoments_uniform M H c C κ hε
  let A (n : ℕ) (a : FitIndex d) : Set (Noise M.toSamplerData n) :=
    {ω | ∃ k ≤ completed n H, δ < |S.survivorMean n k ω (fitTest a) -
      fluidLiveMean M ((k:ℝ)/population n) (fitTest a)|}
  have ht : Tendsto (fun n => ∑ a, (runLaw M.toSamplerData n).real (A n a)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun a _ => S.survivorMean_uniform W E hsel hH
        (measurable_fitTest a) (integrable_fitTest M a) hδ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => measureReal_nonneg)
  intro n
  refine le_trans (measureReal_mono ?_) (measureReal_iUnion_fintype_le (A n))
  rintro ω ⟨k,hk,he⟩
  by_contra hn
  have hs := survivor_grid_mem hH hk
  rw [S.clippedMatrix_eq_fitFromMoments] at he
  exact he.not_ge (hfitδ _ hs _ (fun a => le_of_not_gt fun h =>
    hn (mem_iUnion.mpr ⟨a,k,hk,h⟩))).le

end AdaptiveRule

/-- The covariance actually used to generate each clipped birth converges
uniformly in probability at event times to the deterministic oracle curve.
Only the prior second moment is required. -/
theorem clippedMatrix_uniform (M : Model d) {c C H : ℝ} (hc : 0 < c) (hcC : c ≤ C)
    (κ : ℝ) (hH : 0 ≤ H) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω | ∃ k ≤ completed n H,
      ε < ‖clippedMatrix M c C κ k ((clippedRule M c C κ).live n ω k) (ω.2 k).1 -
        oracleFit M c C κ ((k:ℝ)/population n)‖}) atTop (𝓝 0) :=
  (clippedRule M c C κ).clippedMatrix_consistent (clippedFamily M hc hcC hH)
    (clippedEnvelope M hc hcC κ hH) (clippedSelects M hc hcC κ hH) hH c C κ hε

end ParticleReview
