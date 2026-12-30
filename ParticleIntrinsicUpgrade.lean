module

public import ParticleIntrinsicCap
public import ParticleMixRare
import ParticleIntrinsicRatio
import all EvidenceReportedMoments

/-! # Actual moments of a clipped report

Consistency of the original report gives agreement with its clipped
version with probability tending to one. A uniform fourth moment bound
on the clipped error then gives its scaled bias and variance.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling

namespace ParticleReview.Intrinsic

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {X : ∀ n, Ω n → ℝ} {c V : ℝ}

theorem cap_report (hV : 0 ≤ V) (hm : ∀ n, Measurable (X n))
    (hw : TendstoInDistribution (fun n ω => Real.sqrt (population n) * (X n ω - c))
      atTop id μ (gaussianReal 0 V.toNNReal))
    (h4 : ∃ K : ℝ, ∀ n, (∫ ω, |Real.sqrt (population n) * (cap n (X n ω) - c)| ^ 4 ∂μ n) ≤ K) :
    Mix.Report μ (fun n ω => cap n (X n ω)) c V := by
  let Y (n : ℕ) (ω : Ω n) := cap n (X n ω)
  have hy (n : ℕ) : Measurable (Y n) := (cap_measurable n).comp (hm n)
  have hN : Tendsto population atTop atTop := by
    unfold population
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  let E (n : ℕ) := {ω | population n < |X n ω|}
  have he : Tendsto (fun n => (μ n).real (E n)) atTop (𝓝 0) := by
    have ht := (ENNReal.tendsto_toReal_zero_iff (fun _ => measure_ne_top _ _)).mpr
      (Mix.consistent_of_clt hw 1 zero_lt_one)
    refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ ht
    filter_upwards [hN.eventually (eventually_ge_atTop (1 + |c|))] with n hn
    refine measureReal_mono ?_
    intro ω hω
    change 1 ≤ |X n ω - c|
    have h : population n < |X n ω| := hω
    have h' := abs_sub_le (X n ω) c 0
    simp only [sub_zero] at h'
    linarith
  have hw' : TendstoInDistribution (fun n ω => Real.sqrt (population n) * (Y n ω - c))
      atTop id μ (gaussianReal 0 V.toNNReal) := by
    refine tendstoInDistribution_of_agreement hw (fun n => ((hy n).sub_const c).const_mul _)
      (fun n => measurableSet_lt measurable_const (continuous_abs.measurable.comp (hm n))) he (fun n => ae_of_all _ fun ω hω => ?_)
    have eq : Y n ω = X n ω := cap_eq (le_of_not_gt hω)
    rw [eq]
  obtain ⟨K,hK⟩ := h4
  have hi (n : ℕ) : MemLp (Y n) 4 (μ n) :=
    .of_bound (hy n).aestronglyMeasurable (population n) (ae_of_all _ fun ω => abs_cap_le n _)
  have hb (n : ℕ) :
      MemLp (fun ω => Real.sqrt (population n) * (Y n ω - c)) 4 (μ n) ∧
      (∫ ω, (Real.sqrt (population n) * (Y n ω - c)) ^ 4 ∂μ n) ≤ K := by
    refine ⟨((hi n).sub (memLp_const c)).const_smul (Real.sqrt (population n)),?_⟩
    simpa only [Y,Even.pow_abs (by decide : Even 4)] using hK n
  obtain ⟨hmean,hvar⟩ := gaussian_moments_of_fourth_bound hw' hb
  refine ⟨hy,hw',hmean.congr (fun n => ?_),?_⟩
  · rw [integral_const_mul,integral_sub ((hi n).integrable (by norm_num)) (integrable_const _),
      integral_const,probReal_univ,one_smul]
  · have hn (n : ℕ) : 0 ≤ population n := by unfold population; positivity
    simpa only [variance_const_mul,variance_sub_const (hy _).aestronglyMeasurable,
      Real.sq_sqrt (hn _),Real.coe_toNNReal _ hV] using hvar

end ParticleReview.Intrinsic
