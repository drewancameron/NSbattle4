module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! # Weak convergence under agreement with high probability

The two random elements use the same noise in each row. Test the laws
against bounded continuous functions, so the result applies directly to
the vector J₁ topology without requiring a metric or a moment bound. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace ParticleReview

/-- A single exceptional event in each row suffices, including when the
random elements are versions of entire paths defined almost surely. -/
theorem tendstoInDistribution_of_agreement
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {Ω' : Type*} [MeasurableSpace Ω']
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {X Y : (n : ℕ) → Ω n → E} {Z : Ω' → E}
    (h : TendstoInDistribution X atTop Z μ ν) (hY : ∀ n, Measurable (Y n))
    {B : ∀ n, Set (Ω n)} (hm : ∀ n, MeasurableSet (B n))
    (ht : Tendsto (fun n => (μ n).real (B n)) atTop (𝓝 0))
    (he : ∀ n, ∀ᵐ ω ∂μ n, ω ∉ B n → Y n ω = X n ω) :
    TendstoInDistribution Y atTop Z μ ν := by
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n => (hY n).aemeasurable) h.aemeasurable_limit).mpr fun f => ?_
  have hlim := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    h.forall_aemeasurable h.aemeasurable_limit).mp h f
  have hint {n : ℕ} {W : Ω n → E} (hW : AEMeasurable W (μ n)) :
      Integrable (fun ω => f (W ω)) (μ n) :=
    Integrable.of_bound (f.continuous.measurable.comp_aemeasurable hW).aestronglyMeasurable
      ‖f‖ (ae_of_all _ fun _ => f.norm_coe_le_norm _)
  have hdiff : Tendsto (fun n => (∫ ω, f (Y n ω) ∂μ n) - ∫ ω, f (X n ω) ∂μ n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ht.const_mul (2 * ‖f‖)) (fun _ => norm_nonneg _) (fun n => ?_)
    let g := fun ω => f (Y n ω) - f (X n ω)
    have hg : g =ᵐ[μ n] (B n).indicator g := by
      filter_upwards [he n] with ω hω
      by_cases hb : ω ∈ B n
      · exact (Set.indicator_of_mem hb g).symm
      · rw [Set.indicator_of_notMem hb,show g ω = 0 from sub_eq_zero.mpr (congrArg f (hω hb))]
    rw [← integral_sub (hint (hY n).aemeasurable) (hint (h.forall_aemeasurable n)),
      integral_congr_ae hg, integral_indicator (hm n)]
    exact norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun ω _ =>
      (norm_sub_le _ _).trans (by linarith [f.norm_coe_le_norm (Y n ω), f.norm_coe_le_norm (X n ω)])
  simpa only [sub_add_cancel,zero_add] using hdiff.add hlim

end ParticleReview
