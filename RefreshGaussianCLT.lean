module

public import RefreshConclusion
public import Solution

/-! # The full Gaussian path theorem in the schedule formulation

The primitive noise and limiting law are unchanged. Every public coordinate
is identified as a function before transferring the two weak limits. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace NestedSampling.RefreshSchedule
variable {d m l : ℕ} (M : Model d) (F : Tests M m l)

theorem gaussian_positiveCutoffs_iff :
    (gaussian M).PositiveCutoffs ↔ NestedSampling.PositiveCutoffs M := by
  simp only [PositiveCutoffs, NestedSampling.PositiveCutoffs, gaussian_currentMass, gaussian_revealedMass]

theorem gaussian_stoppedTotal {δ : ℝ} (hδ : 0 < δ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    (gaussian M).stoppedTotal hδ n ω = NestedSampling.stoppedTotal M hδ n ω := by
  classical
  rw [stoppedTotal, gaussian_total, gaussian_stopIndex, NestedSampling.stopIndex,
    NestedSampling.stopTime, dite_eq_left (NestedSampling.stopExists_of_pos M n ω hδ)]
  rfl

theorem gaussian_pathMoments {H : ℝ}
    {W : (n : ℕ) → Noise M.toSamplerData n → ℝ → Coord m l → ℝ}
    {ν : ProbabilityMeasure (LimitPaths H (Coord m l))}
    (h : NestedSampling.PathMoments M F H W ν) :
    (gaussian M).PathMoments (gaussianTests M F) H W ν :=
  ⟨h.finiteRow, h.finiteLimit, h.evenBound, h.supMoments, h.mixed, h.uniformMean,
    by simpa only [gaussian_limitCov] using h.uniformCov⟩

theorem gaussian_companions {H : ℝ} (h : NestedSampling.CompanionEstimates M F H) :
    (gaussian M).CompanionEstimates (gaussianTests M F) H := by
  have he (k : CutoffKind) : (gaussian M).clockError (gaussianTests M F) k =
      NestedSampling.clockError M F k := by
    funext n ω t
    simp only [clockError, NestedSampling.clockError, gaussian_fluctuation]
  constructor
  · intro i
    simp only [correctedCut, gaussian_fluctuation]
    exact h.live i
  · intro k
    simp only [gaussian_fluctuation]
    exact h.mass k
  · intro k
    simp only [gaussian_fluctuation]
    exact h.clock k
  · intro k p hp
    rw [he]
    exact h.taylor k p hp

theorem gaussian_stoppedEvidenceCLT {H : ℝ} (h : NestedSampling.StoppedEvidenceCLT M F H) :
    (gaussian M).StoppedEvidenceCLT (gaussianTests M F) H := by
  intro δ hδ
  obtain ⟨t,ht,he,hu,_,_,hs⟩ := h δ hδ
  refine ⟨t, ht, he, hu, fun n => ((gaussian M).measurable_stopIndex n hδ).aemeasurable,
    fun n ω => (gaussian M).stopExists_of_pos n ω hδ, ?_⟩
  simpa only [gaussian_limitCov, gaussian_stopIndex, gaussian_stoppedTotal] using hs

/-- All Gaussian challenge coordinates, both moment packages, the companions
and the uncapped stopping corollary, for every nonnegative horizon. -/
theorem gaussianJointCLT (H : ℝ) (hH : 0 ≤ H) :
    (gaussian M).JointCLTConclusion (gaussianTests M F) H := by
  obtain ⟨hpos, hm, _, _, ⟨ν, hg, hr, hp, hrm, hpm, he⟩, ho, hc, hs⟩ :=
    generalJointCLT M F H hH
  refine ⟨(gaussian_positiveCutoffs_iff M).mpr hpos, hm,
    refreshBackwardRegular_of_model M _ (gaussian M).markov_moves H,
    refreshCovarianceRegular_of_model M _ (gaussian M).markov_moves _ H,
    ⟨ν, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, gaussian_companions M F hc,
    gaussian_stoppedEvidenceCLT M F hs⟩
  · simpa only [GaussianPathLaw, NestedSampling.GaussianPathLaw, gaussian_limitCov] using hg
  · rw [gaussian_fluctuation]
    exact hr
  · rw [gaussian_fluctuation]
    exact hp
  · rw [gaussian_fluctuation]
    exact gaussian_pathMoments M F hrm
  · rw [gaussian_fluctuation]
    exact gaussian_pathMoments M F hpm
  · rw [gaussian_withEvidence, gaussian_withEvidenceLimit]
    exact he
  · simpa only [gaussian_observation, gaussian_centre] using ho.bias
  · simpa only [gaussian_observation, gaussian_limitCov] using ho.covariance

/-- No extra restriction on the word span is introduced by the list equality. -/
theorem gaussianJointCLT_of_refreshTests
    (G : RefreshTests M (gaussian M).moves m l) (H : ℝ) (hH : 0 ≤ H) :
    (gaussian M).JointCLTConclusion G H := by
  have surj (Rs : List (Kernel (Point d) (Point d)))
      (h : Rs = List.replicate M.T (metropolisKernel M.toSamplerData 0))
      (A : RefreshTests M Rs m l) : ∃ F : Tests M m l, gaussianTestsAt M h F = A := by
    subst Rs
    exact ⟨A.toTests, rfl⟩
  obtain ⟨F, rfl⟩ := surj _ (gaussian_moves M) G
  exact gaussianJointCLT M F H hH

end NestedSampling.RefreshSchedule
