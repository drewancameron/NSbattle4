module

public import ParticleLateSmallKernelRank
public import EvidenceTransitionQuadrature
import KernelComparison
import FluidUniqueness

/-! # One-attempt hazard from the restricted invariant prior

Every partial walk applied to a strict rank indicator has integral t
over the admissible region, even though its individual values change.
Integrating the exact move density against this test retains a factor
t in all errors for a seed outside the target. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {t q c η : ℝ} {u : Point d}

private theorem fine_integral_step {μ : Measure (Point d)} [IsFiniteMeasure μ]
    {w f : Point d → ℝ} (hw : Measurable w) (hf : Measurable f) (bf : ∀ y, |f y| ≤ 1)
    (hn : ∀ y, 0 ≤ f y) (hc : 0 ≤ c) (he : 0 ≤ η)
    (h : ∀ᵐ y ∂μ, |w y - c| ≤ η) (ht : (∫ y, f y ∂μ) = t) (hμ : μ.real univ = q) :
    |(∫ y, w y * (f y - f u) ∂μ) - c*t| ≤ η*t + (c+η) * |f u| * q := by
  have hb : ∀ᵐ y ∂μ, |w y| ≤ c+η := by
    filter_upwards [h] with y hy
    have ha := abs_sub_le (w y) c 0
    rw [sub_zero,sub_zero,abs_of_nonneg hc] at ha
    linarith only [ha,hy]
  have hi : Integrable (fun y => w y * (f y - f u)) μ := by
    apply Integrable.of_bound (hw.mul (hf.sub_const _)).aestronglyMeasurable ((c+η)*(1+1))
    filter_upwards [hb] with y hy
    rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul]
    exact mul_le_mul hy ((abs_sub ..).trans (add_le_add (bf _) (bf _))) (abs_nonneg _)
      (by positivity)
  have hfi : Integrable f μ := .of_bound hf.aestronglyMeasurable 1 (ae_of_all _ bf)
  have hle : ∀ᵐ y ∂μ, ‖w y * (f y - f u) - c*f y‖ ≤ η*f y + (c+η)*|f u| := by
    filter_upwards [h,hb] with y hy hy'
    rw [Real.norm_eq_abs,show w y * (f y - f u) - c*f y =
      (w y - c)*f y - w y*f u by ring]
    apply (abs_sub ..).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (hn y)]
    exact add_le_add (mul_le_mul_of_nonneg_right hy (hn y))
      (mul_le_mul_of_nonneg_right hy' (abs_nonneg _))
  rw [← ht,← integral_const_mul,← integral_sub hi (hfi.const_mul _),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    ((hfi.const_mul η).add (integrable_const ((c+η)*|f u|))) hle).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add (hfi.const_mul η) (integrable_const _),integral_const_mul,
    integral_const,hμ,smul_eq_mul,mul_comm q]

private theorem fine_integral_rank (ht : t ∈ Icc (0:ℝ) 1) (htq : t ≤ q) (j : ℕ) :
    (∫ y in {y | M.mass y < q}, ((attemptTest M q)^[j] (rankMark M t)) y ∂M.prior) = t := by
  rw [integral_iterate_attemptTest_restrict M q j (rankMark_measurable M t) (rankMark_bound M t),
    ← integral_indicator (measurableSet_lt M.measurable_mass measurable_const)]
  have hr : {y | M.mass y < q}.indicator (rankMark M t) = rankMark M t := by
    ext y
    by_cases hy : y ∈ {z | M.mass z < q}
    · exact indicator_of_mem hy _
    rw [indicator_of_notMem hy]
    change ¬ M.mass y < q at hy
    exact (show rankMark M t y = 0 from ite_eq_right (htq.trans (le_of_not_gt hy)).not_gt).symm
  rw [hr,integral_rankMark M ht]

theorem fine_attempt_step (ht : 0 ≤ t) (htq : t ≤ q) (hq : q ≤ 1)
    (hc : 0 ≤ c) (he : 0 ≤ η)
    (h : ∀ y, M.mass y < q →
      |priorMoveFactor M M.toSamplerData.proposalDensity u y - c| ≤ η) (j : ℕ) :
    let f := (attemptTest M q)^[j] (rankMark M t)
    |attemptTest M q f u - f u - c*t| ≤ η*t + (c+η) * |f u| * q := by
  intro f
  have hf : Measurable f := measurable_iterate_attemptTest M q j (rankMark_measurable M t)
  have bf : ∀ x, |f x| ≤ 1 := abs_iterate_attemptTest_le M q j (rankMark_bound M t)
  have hn : ∀ y, 0 ≤ f y := by
    suffices ∀ k : ℕ, 0 ≤ (attemptTest M q)^[k] (rankMark M t) from this j
    intro k
    induction k with
    | zero => exact rankMark_nonneg M t
    | succ k ih => simpa only [Function.iterate_succ_apply'] using attemptTest_nonneg M q ih
  let S := {y | M.mass y < q}
  have hs : MeasurableSet S := measurableSet_lt M.measurable_mass measurable_const
  let w := priorMoveFactor M M.toSamplerData.proposalDensity u
  have hw : Measurable w := measurable_priorMoveFactor M M.toSamplerData.measurable_proposalDensity u
  have hμ : (M.prior.restrict S).real univ = q := by
    rw [measureReal_restrict_apply MeasurableSet.univ,univ_inter]
    exact prior_mass_cut M ⟨ht.trans htq,hq⟩
  rw [attemptTest_eq_prior_quadrature M M.toSamplerData.measurable_proposalDensity
    M.toSamplerData.proposalDensity_nonneg M.toSamplerData.proposal_eq_withDensity q u hf bf,
    add_sub_cancel_left]
  change |(∫ y, S.indicator (fun y => w y * (f y - f u)) y ∂M.prior) - _| ≤ _
  rw [integral_indicator hs]
  exact fine_integral_step hw hf bf hn hc he ((ae_restrict_mem hs).mono h)
    (fine_integral_rank M ⟨ht,htq.trans hq⟩ htq j) hμ

end ParticleReview.Shrinking
