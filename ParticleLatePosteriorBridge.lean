module

public import ParticleLatePosteriorLinear
public import ParticleG3Posterior

/-! # Compatibility with the original G3 posterior output

For a finite list of bounded continuous marks, the bounded Borel
contrast has exactly the original reported value, G3 fit and pivot.
The deterministic variance targets also agree at every finite time.
-/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling NestedSampling.EvidenceBounds
open scoped BoundedContinuousFunction
namespace ParticleReview.Shrinking
variable {d p : ℕ} (M : Model d)

theorem gridPosterior_sum (F : Fin p → Point d → ℝ) (c : Fin p → ℝ) (n : ℕ)
    (ω : Noise M.toSamplerData n) (k : ℕ) :
    gridPosterior (.gaussian M) (fun x => ∑ i, c i * F i x) n ω k =
      ∑ i, c i * gridPosterior (.gaussian M) (F i) n ω k := by
  suffices ∀ s : Finset (Fin p),
      gridPosterior (.gaussian M) (fun x => ∑ i ∈ s, c i * F i x) n ω k =
        ∑ i ∈ s, c i * gridPosterior (.gaussian M) (F i) n ω k from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [gridPosterior,gridTotal,RefreshSchedule.liveMean]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi,← ih]
    have he : (fun x => M.likelihood x * (c i * F i x + ∑ j ∈ s, c j * F j x)) =
        fun x => c i * (M.likelihood x * F i x) + 1 * (M.likelihood x * ∑ j ∈ s, c j * F j x) := by
      funext x
      ring
    unfold gridPosterior
    rw [he,gridTotal_linear_pair,one_mul,add_div,mul_div_assoc]

variable (F : Fin p → Point d →ᵇ ℝ) (c : Fin p → ℝ)

theorem continuousContrast_bb : BB (fun x => ∑ i, c i * F i x) :=
  posteriorContrast_bb (F := fun i x => F i x)
    (fun i => ⟨(F i).continuous.measurable,‖F i‖,fun x => (F i).norm_coe_le_norm x⟩) c

theorem posteriorMean_contrast :
    posteriorMean M (fun x => ∑ i, c i * F i x) = ∑ i, c i * posteriorExpectation M F i :=
  posteriorMean_sum M (F := fun i x => F i x)
    (fun i => ⟨(F i).continuous.measurable,‖F i‖,fun x => (F i).norm_coe_le_norm x⟩) c

private theorem ratio_eq (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) (i : Fin p) :
    gridPosterior (.gaussian M) (F i) n ω k = completedPosterior M F n ω k i := by
  rw [gridPosterior,gaussian_gridTotal,show gridTotal (.gaussian M) M.likelihood n ω k =
    total M.toSamplerData n ω k from RefreshSchedule.gaussian_total M n ω k]
  rfl

theorem gridPosterior_contrast (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    gridPosterior (.gaussian M) (fun x => ∑ i, c i * F i x) n ω k =
      ∑ i, c i * completedPosterior M F n ω k i := by
  rw [gridPosterior_sum M (fun i x => F i x)]
  exact Finset.sum_congr rfl fun i _ => congrArg (c i * ·) (ratio_eq M F n ω k i)

theorem gridPosteriorScore_g3 (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ)
    (i : Fin p) (a : Label n) :
    gridPosteriorScore M (F i) n ω k a = g3PosteriorScore M F n ω k i a := by
  rw [gridPosteriorScore,ratio_eq,show gridTotal (.gaussian M) M.likelihood n ω k =
    total M.toSamplerData n ω k from RefreshSchedule.gaussian_total M n ω k,
    div_eq_inv_mul]
  rfl

theorem gridPosteriorVariance_contrast (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    gridPosteriorVariance M (fun x => ∑ i, c i * F i x) n ω k =
      posteriorContrastVariance c (g3PosteriorCov M F n ω k) := by
  rw [gridPosteriorVariance_sum M (fun i x => F i x),g3PosteriorContrast_eq]
  simp only [gridPosteriorScore_g3]

theorem gridPosteriorPivot_contrast (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    (gridPosterior (.gaussian M) (fun x => ∑ i, c i * F i x) n ω k -
      posteriorMean M (fun x => ∑ i, c i * F i x)) /
      (Real.sqrt (gridPosteriorVariance M (fun x => ∑ i, c i * F i x) n ω k) /
        Real.sqrt (population n)) = g3PosteriorPivot M F c n ω k := by
  simp only [gridPosteriorVariance_contrast,gridPosterior_contrast,posteriorMean_contrast,
    g3PosteriorPivot,g3PosteriorStandardError,mul_sub,Finset.sum_sub_distrib]

theorem posteriorInfluence_variance_contrast {t : ℝ} (ht : 0 ≤ t) :
    scheduledTotalVariance (.gaussian M) t
      (posteriorInfluence M (fun x => ∑ i, c i * F i x)) =
        posteriorContrastVariance c (posteriorCov M F t) := by
  let g := posteriorInfluence M (fun x => ∑ i, c i * F i x)
  have hb := continuousContrast_bb F c
  have hg : BB g := posteriorInfluence_bb M hb.meas hb.bound.choose_spec
  have ha := posteriorContrastMark_bb M F c
  have he : g = fun x => 0 - (-M.evidence⁻¹) * posteriorContrastMark M F c x := by
    funext x
    rw [posteriorContrastMark_eq]
    unfold g posteriorInfluence
    rw [posteriorMean_contrast]
    ring
  have hs {h : Point d → ℝ} (hh : BB h) : markedLimitCov M t g t h =
      M.evidence⁻¹ * markedLimitCov M t (posteriorContrastMark M F c) t h := by
    have hz : markedLimitCov M t (fun _ => 0) t h = 0 := by
      simpa using markedLimitCov_sub_mul_left M (BB.const 0) (BB.const 0) hh 1 ht
    rw [he,markedLimitCov_sub_mul_left M (BB.const 0) ha hh _ ht,hz]
    ring
  change scheduledTotalVariance (.gaussian M) t g = _
  rw [scheduledTotalVariance,g3Gaussian_target M ht ht hg hg,hs hg,markedLimitCov_swap M ha hg ht,
    hs ha,posteriorContrastVariance_eq_marked M F c ht]

end ParticleReview.Shrinking
