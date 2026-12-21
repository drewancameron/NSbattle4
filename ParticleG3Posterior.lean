module

public import ParticleG3PosteriorScore
public import ParticleG3Stopped
public import PosteriorNondegeneracy
public import Mathlib.Analysis.Matrix.Normed
import all PosteriorAnchorInference

/-! # G3. Single-run posterior inference from the seed log

The Gaussian walk supplies the completed numerator and denominator and the
genealogical fit on the same row. At the first uncapped strict stop, the fit
converges in probability to the posterior covariance at the crossing. The
result does not require a moment bound on the stopped fit.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter NestedSampling
open scoped Topology BoundedContinuousFunction Matrix.Norms.Elementwise
namespace ParticleReview
variable {d p : ℕ} (M : Model d) (f : Fin p → Point d →ᵇ ℝ) {H δ t : ℝ}

private theorem posterior_fit_at_index {hH : 0 ≤ H} {u : ClockInterval H}
    {ν : ProbabilityMeasure (PosteriorPath p H)} (K : (n : ℕ) → Noise M.toSamplerData n → ℕ)
    (hm : ∀ n, Measurable (K n))
    (hK : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |(K n ω:ℝ) / population n - (u:ℝ)|}) atTop (𝓝 0))
    (hw : TendstoInDistribution (fun n ω => posteriorErrors M f n ω (K n ω)) atTop
      (posteriorLimit M f hH u) (runLaw M.toSamplerData) ν.toMeasure)
    (i j : Fin p) :
    PosteriorConsistent M (fun n ω => g3PosteriorCov M f n ω (K n ω) i j)
      (posteriorCov M f u i j) := by
  simp_rw [g3PosteriorCov_eq]
  refine fittedPosteriorCov_consistent (M := M) (K := K) (f := f) (ν := ν) (t := u) (hH := hH)
    (C := fun n ω => g3PosteriorMarkCov M f n ω (K n ω)) hm hw ?_ i j
  intro a b
  have ha := posteriorMark_bb M f a
  have hb := posteriorMark_bb M f b
  exact ⟨fun n => measurable_g3TotalCov_at_index (.gaussian M) ha.meas hb.meas n (hm n),
    g3TotalCov_at_index M u.2.1 ha hb K hK⟩

theorem g3CompletedPosteriorCov_consistent (hH : 0 ≤ H) (i j : Fin p) :
    PosteriorConsistent M (fun n ω => g3PosteriorCov M f n ω (completed n H) i j)
      (posteriorCov M f H i j) := by
  obtain ⟨ν,_,_,_,hw⟩ := completedPosterior_clt M f hH
  exact posterior_fit_at_index M f (ν := ν) (hH := hH) (u := ⟨H,hH,le_rfl⟩)
    (fun n _ => completed n H) (fun _ => measurable_const) (posterior_fixed_clock M hH) hw i j

theorem g3ReportedPosteriorCov_consistent (hδ : 0 < δ) (ht : 0 < t)
    (heq : remainderCentre M t = δ * deadCentre M t) (i j : Fin p) :
    PosteriorConsistent M (fun n ω => g3PosteriorCov M f n ω (stopIndex M.toSamplerData n ω δ) i j)
      (posteriorCov M f t i j) := by
  obtain ⟨ν,_,_,_,hw⟩ := reportedPosterior_clt M f hδ ht heq (lt_add_one t)
  exact posterior_fit_at_index M f (ν := ν) (hH := (ht.trans (lt_add_one t)).le)
    (u := ⟨t,ht.le,(lt_add_one t).le⟩) (fun n ω => stopIndex M.toSamplerData n ω δ)
    (fun n => measurable_stopIndex _ n δ) (fun _ => stopIndexLLN M hδ ht heq)
    (hw.continuous_comp continuous_snd) i j

/-- The entire matrix converges in probability in maximum-entry norm. -/
theorem g3CompletedPosteriorCov_norm_consistent (hH : 0 ≤ H) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ε ≤
      ‖g3PosteriorCov M f n ω (completed n H) - posteriorCov M f H‖}) atTop (𝓝 0) :=
  posteriorCov_norm_consistent (C := fun n ω => g3PosteriorCov M f n ω (completed n H))
    (g3CompletedPosteriorCov_consistent M f hH) ε hε

/-- The matrix uses the uncapped event and converges to the covariance
of the Gaussian limit at the deterministic crossing. -/
theorem g3ReportedPosteriorCov_norm_consistent (hδ : 0 < δ) (ht : 0 < t)
    (heq : remainderCentre M t = δ * deadCentre M t) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ε ≤
      ‖g3PosteriorCov M f n ω (stopIndex M.toSamplerData n ω δ) - posteriorCov M f t‖})
        atTop (𝓝 0) :=
  posteriorCov_norm_consistent
    (C := fun n ω => g3PosteriorCov M f n ω (stopIndex M.toSamplerData n ω δ))
    (g3ReportedPosteriorCov_consistent M f hδ ht heq) ε hε

theorem g3CompletedPosterior_standardNormal (hH : 0 ≤ H)
    (a : Fin p → ℝ) (ha : 0 < posteriorContrastVariance a (posteriorCov M f H)) :
    TendstoInDistribution (fun n ω => g3PosteriorPivot M f a n ω (completed n H)) atTop id
      (runLaw M.toSamplerData) (gaussianReal 0 1) := by
  obtain ⟨_,hg,hm,_,hw⟩ := completedPosterior_clt M f hH
  simp_rw [g3PosteriorPivot_eq]
  exact posteriorContrast_standardNormal (K := fun n _ => completed n H)
    (C := fun n ω => g3PosteriorCov M f n ω (completed n H)) hg hm hw
    (g3CompletedPosteriorCov_consistent M f hH) a ha

theorem g3ReportedPosterior_standardNormal (hδ : 0 < δ) (ht : 0 < t)
    (heq : remainderCentre M t = δ * deadCentre M t)
    (a : Fin p → ℝ) (ha : 0 < posteriorContrastVariance a (posteriorCov M f t)) :
    TendstoInDistribution (fun n ω => g3PosteriorPivot M f a n ω (stopIndex M.toSamplerData n ω δ))
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 1) := by
  obtain ⟨_,hg,hm,_,hw⟩ := reportedPosterior_clt M f hδ ht heq (lt_add_one t)
  simp_rw [g3PosteriorPivot_eq]
  exact posteriorContrast_standardNormal (K := fun n ω => stopIndex M.toSamplerData n ω δ)
    (hH := (ht.trans (lt_add_one t)).le) (t := ⟨t,ht.le,(lt_add_one t).le⟩)
    (C := fun n ω => g3PosteriorCov M f n ω (stopIndex M.toSamplerData n ω δ))
    hg hm (hw.continuous_comp continuous_snd)
    (g3ReportedPosteriorCov_consistent M f hδ ht heq) a ha

/-- Nonconstancy under the prior suffices, even at time zero. -/
theorem g3CompletedPosterior_nonconstant_standardNormal (hH : 0 ≤ H) (a : Fin p → ℝ)
    (hn : ¬ ∃ c : ℝ, (fun x => ∑ i, a i * f i x) =ᵐ[M.prior] fun _ => c) :
    TendstoInDistribution (fun n ω => g3PosteriorPivot M f a n ω (completed n H)) atTop id
      (runLaw M.toSamplerData) (gaussianReal 0 1) :=
  g3CompletedPosterior_standardNormal M f hH a (posteriorContrastVariance_pos M f a hH hn)

/-- The reported pivot requires no value of the deterministic crossing. -/
theorem g3ReportedPosterior_nonconstant_standardNormal (hδ : 0 < δ) (a : Fin p → ℝ)
    (hn : ¬ ∃ c : ℝ, (fun x => ∑ i, a i * f i x) =ᵐ[M.prior] fun _ => c) :
    TendstoInDistribution (fun n ω => g3PosteriorPivot M f a n ω (stopIndex M.toSamplerData n ω δ))
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 1) := by
  obtain ⟨t,ht,heq,-⟩ := exists_unique_evidenceCrossing M hδ
  exact g3ReportedPosterior_standardNormal M f hδ ht heq a
    (posteriorContrastVariance_pos M f a ht.le hn)

end ParticleReview
