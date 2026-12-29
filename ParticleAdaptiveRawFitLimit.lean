module

public import ParticleAdaptiveFitLimit
import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Target A. Uniform consistency before clipping

At event k+1, remove the label selected by the fresh order from the
cloud after k replacements. Compare the covariance of all n+1 survivors
to the fluid covariance at k/(n+2). The exceptional event includes the
next birth needed by the last partial cell. The estimate is on the
clipped row and requires only the prior second moment. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
open scoped MatrixOrder Matrix.Norms.L2Operator
namespace ParticleReview
variable {d : ℕ}

theorem continuous_covFromMoments : Continuous (covFromMoments (d := d)) := by
  apply continuous_matrix
  intro i j
  simp only [covFromMoments,Matrix.of_apply]
  fun_prop

/-- Uniform continuity at the compact set of fluid moments. The other
moment vector may be off that set, with singular covariance. -/
theorem covFromMoments_uniform (M : Model d) (H : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Icc 0 H, ∀ u : FitIndex d → ℝ,
      (∀ a, |u a - fluidLiveMean M s (fitTest a)| ≤ δ) →
      ‖covFromMoments u - oracleCov M s‖ < ε := by
  let G := fun s : ℝ => fun a : FitIndex d => fluidLiveMean M s (fitTest a)
  have hG : Continuous G := continuous_pi fun a =>
    continuous_fluidLiveMean_integrable M (measurable_fitTest a) (integrable_fitTest M a)
  have hk : IsCompact (G '' Icc 0 H) := isCompact_Icc.image hG
  have hu := hk.uniformContinuousAt_of_continuousAt covFromMoments
    (fun _ _ => continuous_covFromMoments.continuousAt) (Metric.dist_mem_uniformity hε)
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformity_basis_dist_le.mem_iff.mp hu
  refine ⟨δ,hδ,?_⟩
  intro s hs u h
  have hv : dist (G s) u ≤ δ := by
    rw [dist_comm]
    exact (dist_pi_le_iff hδ.le).mpr fun a => by rw [Real.dist_eq]; exact h a
  have ht : dist (covFromMoments (G s)) (covFromMoments u) < ε :=
    hd (a := (G s,u)) hv ⟨s,hs,rfl⟩
  rw [dist_comm,dist_eq_norm] at ht
  simpa only [G,covFromMoments_oracle] using ht

namespace AdaptiveRule
variable {M : Model d} (S : AdaptiveRule M)

theorem rawCov_eq_covFromMoments (n k : ℕ) (ω : Noise M.toSamplerData n) :
    empiricalCov (S.live n ω k ∘ (victim M.toSamplerData (S.live n ω k) (ω.2 k).1).succAbove) =
      covFromMoments (fun a => S.survivorMean n k ω (fitTest a)) :=
  (covFromMoments_empirical _).symm

theorem measurable_rawCov (n k : ℕ) :
    Measurable (fun ω : Noise M.toSamplerData n =>
      empiricalCov (S.live n ω k ∘ (victim M.toSamplerData (S.live n ω k) (ω.2 k).1).succAbove)) := by
  simp_rw [S.rawCov_eq_covFromMoments]
  exact continuous_covFromMoments.measurable.comp
    (Measurable.of_eval fun a => S.measurable_survivorMean n k (measurable_fitTest a))

theorem measurableSet_rawCov_error (H ε : ℝ) (n : ℕ) :
    MeasurableSet {ω : Noise M.toSamplerData n | ∃ k ≤ completed n H,
      ε < ‖empiricalCov (S.live n ω k ∘
          (victim M.toSamplerData (S.live n ω k) (ω.2 k).1).succAbove) -
        oracleCov M ((k:ℝ)/population n)‖} := by
  simp only [ofPred_exists]
  apply MeasurableSet.iUnion
  intro k
  by_cases hk : k ≤ completed n H
  · simp only [hk,true_and]
    exact measurableSet_lt measurable_const ((S.measurable_rawCov n k).sub_const _).norm
  · simp [hk]

/-- Apply the survivor estimates to the finitely many coordinates and
coordinate products with the same tolerance at every event time. -/
theorem rawCov_consistent {P : Type} (W : WalkFamily M P) {H : ℝ} (E : S.Envelope H)
    (hsel : S.Selects W H) (hH : 0 ≤ H) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω | ∃ k ≤ completed n H,
      ε < ‖empiricalCov (S.live n ω k ∘
          (victim M.toSamplerData (S.live n ω k) (ω.2 k).1).succAbove) -
        oracleCov M ((k:ℝ)/population n)‖}) atTop (𝓝 0) := by
  obtain ⟨δ,hδ,hcovδ⟩ := covFromMoments_uniform M H hε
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
  rw [S.rawCov_eq_covFromMoments] at he
  exact he.not_ge (hcovδ _ (survivor_grid_mem hH hk) _ (fun a => le_of_not_gt fun h =>
    hn (mem_iUnion.mpr ⟨a,k,hk,h⟩))).le

end AdaptiveRule

/-- Unscaled empirical covariance on the clipped row, uniformly in
operator norm before any spectral clipping or singularity fallback. -/
theorem rawCov_uniform (M : Model d) {c C H : ℝ} (hc : 0 < c) (hcC : c ≤ C)
    (κ : ℝ) (hH : 0 ≤ H) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω | ∃ k ≤ completed n H,
      ε < ‖empiricalCov ((clippedRule M c C κ).live n ω k ∘
          (victim M.toSamplerData ((clippedRule M c C κ).live n ω k) (ω.2 k).1).succAbove) -
        oracleCov M ((k:ℝ)/population n)‖}) atTop (𝓝 0) :=
  (clippedRule M c C κ).rawCov_consistent (clippedFamily M hc hcC hH)
    (clippedEnvelope M hc hcC κ hH) (clippedSelects M hc hcC κ hH) hH hε

end ParticleReview
