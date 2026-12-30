module

public import ParticleMixRare
import all EvidenceReportedMoments

/-! # Bias and variance from an eventual fourth moment bound

The first few reports may lack even a second moment. Replace the scaled
errors on that finite prefix by zero only for the moment argument, then
recover both limits on the original reports by eventual equality. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter NestedSampling Topology
namespace ParticleReview.Intrinsic

/-- The weak limit and a fourth moment bound on all sufficiently large
rows imply the reported bias and variance limits, including at V = 0. -/
theorem eventual_report {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X : ∀ n, Ω n → ℝ} {c V : ℝ} (hV : 0 ≤ V) (hm : ∀ n, Measurable (X n))
    (hw : TendstoInDistribution (fun n ω => Real.sqrt (population n) * (X n ω - c))
      atTop id μ (gaussianReal 0 V.toNNReal))
    (h4 : ∃ K : ℝ, ∀ᶠ n in atTop,
      Integrable (fun ω => |Real.sqrt (population n) * (X n ω - c)| ^ 4) (μ n) ∧
      (∫ ω, |Real.sqrt (population n) * (X n ω - c)| ^ 4 ∂μ n) ≤ K) :
    Mix.Report μ X c V := by
  obtain ⟨K,hK⟩ := h4
  obtain ⟨N,hN⟩ := eventually_atTop.mp hK
  let Y (n : ℕ) (ω : Ω n) := if N ≤ n then Real.sqrt (population n) * (X n ω - c) else 0
  have he (n) (hn : N ≤ n) :
      Y n = fun ω => Real.sqrt (population n) * (X n ω - c) := by
    funext ω
    exact ite_eq_left hn
  have hy : TendstoInDistribution Y atTop id μ (gaussianReal 0 V.toNNReal) := by
    refine ⟨fun n => ?_,hw.aemeasurable_limit,hw.tendsto.congr' ?_⟩
    · by_cases hn : N ≤ n
      · rw [he n hn]
        exact hw.forall_aemeasurable n
      · simp only [Y,ite_eq_right hn]
        exact aemeasurable_const
    · filter_upwards [eventually_ge_atTop N] with n hn
      exact Subtype.ext (congrArg (μ n).map (he n hn).symm)
  have hb (n) : MemLp (Y n) 4 (μ n) ∧ (∫ ω, Y n ω ^ 4 ∂μ n) ≤ max K 0 := by
    by_cases hn : N ≤ n
    · constructor
      · rw [← integrable_norm_rpow_iff (hy.forall_aemeasurable n).aestronglyMeasurable
          (by norm_num) (by norm_num),he n hn]
        norm_num [Real.norm_eq_abs]
        simpa only [abs_mul] using (hN n hn).1
      · rw [he n hn]
        exact le_trans (by simpa only [Even.pow_abs (by decide : Even 4)] using
          (hN n hn).2 : (∫ ω, (Real.sqrt (population n) * (X n ω - c)) ^ 4 ∂μ n) ≤ K)
          (le_max_left _ _)
    · simp only [Y,ite_eq_right hn]
      exact ⟨memLp_const _,by simp⟩
  obtain ⟨hbias,hvar⟩ := gaussian_moments_of_fourth_bound hy hb
  rw [Real.coe_toNNReal _ hV] at hvar
  refine ⟨hm,hw,hbias.congr' ?_,hvar.congr' ?_⟩
  · filter_upwards [eventually_ge_atTop N] with n hn
    have hi := (hb n).1.integrable (by norm_num)
    rw [he n hn,integrable_const_mul_iff (isUnit_iff_ne_zero.mpr
      (by unfold population; positivity))] at hi
    have hx : Integrable (X n) (μ n) := by
      have h := hi.add (integrable_const c)
      change Integrable (fun ω => X n ω - c + c) (μ n) at h
      simpa only [sub_add_cancel] using h
    rw [he n hn,integral_const_mul,integral_sub hx (integrable_const _),
      integral_const,probReal_univ,one_smul]
  · filter_upwards [eventually_ge_atTop N] with n hn
    rw [he n hn,variance_const_mul,variance_sub_const (hm n).aestronglyMeasurable,
      Real.sq_sqrt (by unfold population; positivity)]

end ParticleReview.Intrinsic
