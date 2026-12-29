module

public import ParticleLateStopSharp
public import ParticleLateStopMedian
import ParticlePlateauMedian
import PosteriorPaths

/-! # Distributional tests for the physical stop

Divide out the evidence to express the variance on the original time
scale. A deficit of mass near zero excludes a centered Gaussian and
survives studentization because the fitted variance is positive with
probability tending to one. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real NestedSampling
open scoped Topology NNReal
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ}

/-- Original time units, with the orientation deterministic minus observed. -/
theorem shrinking_time_raw (hdim : (d : ℝ) < 4 * M.b)
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)) :
    TendstoInDistribution (fun n ω => sqrt (population n) * (t n - firstHitTime M (δ n) n ω))
      atTop id (runLaw M.toSamplerData)
      (gaussianReal 0 (lateVariance M / M.evidence ^ 2).toNNReal) := by
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  have h := (shrinking_time_subcritical M hdim hδ hd ht).1.continuous_comp
    (g := fun x : ℝ => x / M.evidence) (by fun_prop)
  have h' : TendstoInDistribution
      (fun n ω => sqrt (population n) * (t n - firstHitTime M (δ n) n ω))
      atTop (fun x => x / M.evidence) (runLaw M.toSamplerData)
      (gaussianReal 0 (lateVariance M).toNNReal) := by
    apply h.congr
    · intro n
      apply ae_of_all
      intro ω
      dsimp
      field_simp
    · exact EventuallyEq.rfl
  refine ⟨h'.forall_aemeasurable,aemeasurable_id,?_⟩
  convert! h'.tendsto using 2
  have hs : NNReal.mk (M.evidence ^ 2) (sq_nonneg _) = (M.evidence ^ 2).toNNReal :=
    Subtype.ext (by simp [Real.toNNReal_of_nonneg (sq_nonneg _)])
  simp [gaussianReal_map_div_const,hs,Real.toNNReal_div' (sq_nonneg _)]

/-- The G3 pivot uses the same strict prefix as the numerator. The zero
fit convention is retained. -/
theorem shrinking_time_pivot_failure {c u : ℝ} (hc : 0 < c) (hu : 0 < u)
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hm : ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real {ω |
      sqrt (population n) * (t n - firstHitTime M (δ n) n ω) ≤ u} ≤ 1/2 - c)
    {v : ℝ≥0} (hv : 0 < v) :
    let D := fun n ω => t n - firstHitTime M (δ n) n ω
    let K := fun n ω => stopIndex M.toSamplerData n ω (δ n)
    ¬ TendstoInDistribution (fun n ω => stoppedTotal M (hδ n) n ω * D n ω /
      g3EvidenceSE M n (K n ω) ω) atTop id (runLaw M.toSamplerData) (gaussianReal 0 v) := by
  intro D K h
  have hh := half_of_gaussian_limit h hv
  obtain ⟨_,_,_,_,hl⟩ := shrinkingEvidence_all M hδ hd
  have hp := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hl.fit_positive
  rw [ENNReal.toReal_zero] at hp
  refine (show (1:ℝ)/2 - c/2 < 1/2 by linarith).not_ge (le_of_tendsto hh ?_)
  filter_upwards [hm,hp.eventually_lt_const (half_pos hc)] with n hn hfit
  change (runLaw M.toSamplerData n).real {ω | g3EvidenceVariance M n (K n ω) ω ≤ 0} < c/2 at hfit
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hfit.le hn).trans (by linarith)))
  intro ω hω
  apply or_iff_not_imp_left.mpr
  intro hpos
  have hse : 0 < g3EvidenceSE M n (K n ω) ω :=
    div_pos (sqrt_pos.mpr (lt_of_not_ge hpos)) (by unfold population; positivity)
  have he : stoppedTotal M (hδ n) n ω = total M.toSamplerData n ω (K n ω) :=
    Option.some.inj ((reportedEvidence_of_pos M (hδ n) n ω).symm.trans
      (reportedEvidence_of_hit _ _ _ _ (stopExists_of_pos M n ω (hδ n))))
  have hz : 0 < stoppedTotal M (hδ n) n ω := he.symm ▸ completedPosterior_denominator_pos M n ω _
  change stoppedTotal M (hδ n) n ω * D n ω / g3EvidenceSE M n (K n ω) ω ≤ 0 at hω
  rw [div_le_iff₀ hse,zero_mul] at hω
  exact (mul_nonpos_of_nonneg_of_nonpos (sqrt_nonneg _)
    (nonpos_of_mul_nonpos_right hω hz)).trans hu.le

end ParticleReview.Shrinking
