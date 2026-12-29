module

public import ParticleOccupancyStopTimeMedian
import all ParticleLateStopMedian
import all ParticlePlateauMedian
import PosteriorPaths

/-! # Necessary scale for uncorrected normal time inference

A centered Gaussian limit of any variance for physical time gives the
required lower bound at every positive shift. A nondegenerate centered
Gaussian limit of the fitted pivot gives it by the sign of the numerator,
since a zero fitted variance has vanishing probability. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real NestedSampling
open scoped Topology NNReal
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ}

private theorem submesh_ratio_of_median (hδ : ∀ n, 0 < δ n)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hm : ∀ u b : ℝ, 0 < u → 0 < b → ∀ᶠ n in atTop, 1/2 - b <
      (runLaw M.toSamplerData n).real {ω |
        sqrt (population n) * (t n - firstHitTime M (δ n) n ω) ≤ u}) :
    Tendsto (occupancyTimeRatio M δ) atTop (𝓝 0) := by
  rcases le_or_gt (d:ℝ) (4 * M.b) with hdim|hdim
  · exact occupancyTimeRatio_zero M hδ hρ hdim
  apply tendsto_order.mpr
  refine ⟨fun b hb => Eventually.of_forall fun n => hb.trans (occupancyTimeRatio_pos M δ n),?_⟩
  intro v hv
  obtain ⟨u,b,hu,hb,h⟩ := submesh_time_margin M hδ hρ ht hdim hv
  filter_upwards [h,hm u b hu hb] with n hn hm'
  exact lt_of_not_ge fun hge => hm'.not_ge (hn hge)

theorem submesh_time_necessary (hδ : ∀ n, 0 < δ n)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    {v : ℝ≥0} (h : TendstoInDistribution
      (fun n ω => sqrt (population n) * (t n - firstHitTime M (δ n) n ω))
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 v)) :
    Tendsto (occupancyTimeRatio M δ) atTop (𝓝 0) := by
  apply submesh_ratio_of_median M hδ hρ ht
  intro u b hu hb
  have hl : 1/2 ≤ (gaussianReal 0 v).real (Iic u) := by
    by_cases hv : v = 0
    · simp [hv,measureReal_def,hu.le]
      norm_num
    rw [← gaussian_half (pos_of_ne_zero hv)]
    exact measureReal_mono (Iic_subset_Iic.mpr hu.le)
  exact (stop_cdf h u hu.ne').eventually_const_lt ((sub_lt_self _ hb).trans_le hl)

theorem submesh_time_pivot_necessary (hδ : ∀ n, 0 < δ n)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    {v : ℝ≥0} (hv : 0 < v)
    (h : TendstoInDistribution (fun n ω => stoppedTotal M (hδ n) n ω *
      (t n - firstHitTime M (δ n) n ω) /
      g3EvidenceSE M n (stopIndex M.toSamplerData n ω (δ n)) ω)
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 v)) :
    Tendsto (occupancyTimeRatio M δ) atTop (𝓝 0) := by
  apply submesh_ratio_of_median M hδ hρ ht
  intro u b hu hb
  have hh := half_of_gaussian_limit h hv
  obtain ⟨_,_,_,_,hl⟩ := shrinkingEvidence_all M hδ (mesh_tolerance_zero hρ)
  have hp := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hl.fit_positive
  rw [ENNReal.toReal_zero] at hp
  filter_upwards [hh.eventually_const_lt (sub_lt_self _ (half_pos hb)),
    hp.eventually_lt_const (half_pos hb)] with n hn hfit
  let K := fun ω => stopIndex M.toSamplerData n ω (δ n)
  change (runLaw M.toSamplerData n).real {ω | g3EvidenceVariance M n (K ω) ω ≤ 0} < b/2 at hfit
  have hle : 1/2 - b/2 < (runLaw M.toSamplerData n).real
      {ω | g3EvidenceVariance M n (K ω) ω ≤ 0} + (runLaw M.toSamplerData n).real
      {ω | sqrt (population n) * (t n - firstHitTime M (δ n) n ω) ≤ u} := by
    refine hn.trans_le ((measureReal_mono ?_).trans (measureReal_union_le ..))
    intro ω hω
    apply or_iff_not_imp_left.mpr
    intro hpos
    have hse : 0 < g3EvidenceSE M n (K ω) ω :=
      div_pos (sqrt_pos.mpr (lt_of_not_ge hpos)) (by unfold population; positivity)
    have he : stoppedTotal M (hδ n) n ω = total M.toSamplerData n ω (K ω) :=
      Option.some.inj ((reportedEvidence_of_pos M (hδ n) n ω).symm.trans
        (reportedEvidence_of_hit _ _ _ _ (stopExists_of_pos M n ω (hδ n))))
    have hz : 0 < stoppedTotal M (hδ n) n ω := he.symm ▸ completedPosterior_denominator_pos M n ω _
    change stoppedTotal M (hδ n) n ω * (t n - firstHitTime M (δ n) n ω) /
      g3EvidenceSE M n (K ω) ω ≤ 0 at hω
    rw [div_le_iff₀ hse,zero_mul] at hω
    exact (mul_nonpos_of_nonneg_of_nonpos (sqrt_nonneg _)
      (nonpos_of_mul_nonpos_right hω hz)).trans hu.le
  linarith only [hle,hfit]

end ParticleReview.Shrinking
