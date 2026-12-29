module

public import ParticleLatePosterior
public import ParticleG3Stopped
import StoppedEvidenceLLN

/-! # Consistency of the posterior G3 fit at a finite limiting time

The total and ratio are consistent at every selected index. Only the
G3 Grams require convergence of the rescaled index to the fixed time.
A positive fixed tolerance supplies such an index by the stopping law.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology NestedSampling NestedSampling.EvidenceBounds
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {f : Point d → ℝ} {B t δ : ℝ} {k : EventRule M}

private theorem select_consistent (A : ∀ n, Noise M.toSamplerData n → ℕ → ℝ) (a : ℝ)
    (hm : ∀ n, Measurable (fun ω => A n ω (k n ω)))
    (ha : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (runLaw M.toSamplerData n).real
      {ω | ∃ i, ε ≤ |A n ω i - a|}) atTop (𝓝 0)) :
    PosteriorConsistent M (fun n ω => A n ω (k n ω)) a := by
  refine ⟨hm,fun ε hε => ?_⟩
  have h := ENNReal.tendsto_ofReal (ha ε hε)
  rw [ENNReal.ofReal_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
  intro n
  change runLaw M.toSamplerData n {ω | ε ≤ |A n ω (k n ω) - a|} ≤
    ENNReal.ofReal ((runLaw M.toSamplerData n).real {ω | ∃ i, ε ≤ |A n ω i - a|})
  rw [ofReal_measureReal]
  exact measure_mono fun ω hω => ⟨k n ω,hω⟩

private theorem evidence_consistent (hm : ∀ n, Measurable (k n)) :
    PosteriorConsistent M (fun n ω => gridTotal (.gaussian M) M.likelihood n ω (k n ω))
      M.evidence := by
  let S := RefreshSchedule.gaussian M
  have hL := likelihood M
  refine select_consistent M (k := k) (gridTotal S M.likelihood) M.evidence ?_
    (fun _ hε => gridTotal_uniform_lln S (RefreshSchedule.gaussian_reversible M)
      hL.meas hL.bound.choose_spec hε)
  intro n
  let F := fun z : Noise M.toSamplerData n × ℕ => gridTotal S M.likelihood n z.1 z.2
  have hF : Measurable F :=
    measurable_from_prod_countable_left (f := F) (measurable_gridTotal S hL.meas n)
  change Measurable (F ∘ fun ω => (ω,k n ω))
  exact hF.comp (measurable_id.prodMk (hm n))

/-- A measurable index may be chosen after examining the full row. -/
theorem gridPosteriorVariance_fixed (hf : Measurable f) (bf : ∀ x, |f x| ≤ B)
    (ht : 0 ≤ t) (hm : ∀ n, Measurable (k n))
    (hk : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |(k n ω:ℝ) / population n - t|}) atTop (𝓝 0)) :
    PosteriorConsistent M (fun n ω => gridPosteriorVariance M f n ω (k n ω))
      (scheduledTotalVariance (.gaussian M) t (posteriorInfluence M f)) := by
  let S := RefreshSchedule.gaussian M
  have hrev := RefreshSchedule.gaussian_reversible M
  have hZ : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  have hL := likelihood M
  have hz := evidence_consistent M hm
  have hp := select_consistent M (k := k) (gridPosterior S f) (posteriorMean M f)
    (measurable_gridPosterior_index M hf hm) (fun _ hε => gridPosterior_uniform_lln S hrev hf bf hε)
  have ha := (PosteriorConsistent.const M M.evidence).mul (hz.inv hZ.ne')
  have hb := ((PosteriorConsistent.const M (posteriorMean M f)).sub hp).mul (hz.inv hZ.ne')
  have hg := posteriorInfluence_bb M hf bf
  have hU {g : Point d → ℝ} (bg : BB g) :
      PosteriorConsistent M (fun n ω => lateCov S g g n ω (k n ω) (k n ω))
        (scheduledTotalVariance S t g) := by
    rw [scheduledTotalVariance,g3Gaussian_target M ht ht bg bg]
    exact ⟨fun n => measurable_g3TotalCov_at_index S bg.meas bg.meas n (hm n),
      g3TotalCov_at_index M ht bg bg k hk⟩
  have hx := hU hg
  have hy := hU hL
  have hs := hU (hg.add hL)
  have hw := (((ha.mul ha).mul hx).add ((hb.mul hb).mul hy)).add
    ((ha.mul hb).mul ((hs.sub hx).sub hy))
  simp only [gridPosteriorVariance_eq]
  simpa only [mul_inv_cancel₀ hZ.ne',sub_self,zero_mul,mul_zero,one_mul,add_zero] using hw

theorem gridPosteriorVariance_stopped (hf : Measurable f) (bf : ∀ x, |f x| ≤ B)
    (hδ : 0 < δ) (ht : 0 < t) (heq : remainderCentre M t = δ * deadCentre M t) :
    PosteriorConsistent M
      (fun n ω => gridPosteriorVariance M f n ω (stopIndex M.toSamplerData n ω δ))
      (scheduledTotalVariance (.gaussian M) t (posteriorInfluence M f)) :=
  gridPosteriorVariance_fixed M hf bf ht.le (fun _ => measurable_stopIndex ..)
    (fun _ => stopIndexLLN M hδ ht heq)

end ParticleReview.Shrinking
