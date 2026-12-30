module

public import ParticleSectionResponseReports

/-! # Linearisation of the posterior report on exact shared sections

At a consistent measurable index the scaled posterior error differs from
the scaled total of the normalised contrast by a term that vanishes in
probability. Both reports are read on the same direct noise at the same
index. Off the event of a zero denominator the difference is exactly the
posterior report times the relative denominator error. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set Filter Topology
namespace ParticleReview.Growing
open Pool Location

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z L u : X → ℝ} {F : ℝ → X → Ω → X} {H : ℝ}

/-- The posterior report and the report of the normalised contrast agree
to first order at any consistent measurable index. -/
theorem SectionRun.posterior_linearize (S : SectionRun π μ ν D Q z F)
    (hH : 0 ≤ H) (hL : Measurable L) (bL : ∃ C : ℝ, ∀ x, |L x| ≤ C)
    (hu : Measurable u) (bu : ∃ C : ℝ, ∀ x, |u x| ≤ C) (hp : 0 < ∫ x, L x ∂π)
    {J : ∀ n, DirectNoise X Ω n → ℕ} (hm : ∀ n, Measurable (J n))
    (hJ : SectionConsistent π μ H J) (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun n => directLaw π μ n {ζ | ε ≤ |sectionPosteriorReport π z F L u (J n ζ) ζ -
      sectionReport π z F (fun x => (∫ y, L y ∂π)⁻¹ * sectionContrast π L u x) (J n ζ) ζ|})
      atTop (𝓝 0) := by
  let T (n : ℕ) (ζ : DirectNoise X Ω n) := History.total z L n (J n ζ) (directHistory z F n ζ)
  let Y (n : ℕ) (ζ : DirectNoise X Ω n) :=
    sectionPosteriorReport π z F L u (J n ζ) ζ * (1 - T n ζ / ∫ x, L x ∂π)
  have hD := S.denominator_consistent hL bL J hm hJ
  have hP := S.gaussian_posterior hH hL bL hu bu hp hm hJ
  have hY (n : ℕ) : Measurable (Y n) :=
    (measurable_sectionPosteriorReport π S.rank S.draw hL hu (hm n)).mul
      (measurable_const.sub ((hD.meas n).div_const _))
  have hc : IsClosed {x : ℝ | ε ≤ |x|} := isClosed_le continuous_const continuous_abs
  have h := continuous_comp_slutsky_rows
    (g := fun p : ℝ × ℝ => p.1 * (1 - p.2 / ∫ x, L x ∂π)) (by fun_prop) hP hD.meas hD.tends
  have hi := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto hc
  have hpre : (fun ω : ℝ => id ω * (1 - (∫ x, L x ∂π) / ∫ x, L x ∂π)) ⁻¹' {x : ℝ | ε ≤ |x|} =
      ∅ := by
    ext ω
    simp [div_self hp.ne',he]
  have hz : (gaussianReal 0 (sectionPosteriorVariance π D Q z L u H).toNNReal).map
      (fun ω : ℝ => id ω * (1 - (∫ x, L x ∂π) / ∫ x, L x ∂π)) {x : ℝ | ε ≤ |x|} = 0 := by
    rw [Measure.map_apply (by fun_prop) hc.measurableSet,hpre,measure_empty]
  have hl : limsup (fun n => (directLaw π μ n).map (Y n) {x : ℝ | ε ≤ |x|}) atTop ≤ 0 :=
    hi.trans hz.le
  have ht := tendsto_of_le_liminf_of_limsup_le bot_le hl
  have hs := ht.add (hD.tends _ hp)
  rw [add_zero] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => bot_le)
    (fun n => ?_)
  change _ ≤ (directLaw π μ n).map (Y n) {x : ℝ | ε ≤ |x|} + _
  rw [Measure.map_apply (hY n) hc.measurableSet]
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ζ hζ
  by_cases hn : T n ζ = 0
  · right
    change (∫ x, L x ∂π) ≤ |T n ζ - ∫ x, L x ∂π|
    rw [hn,zero_sub,abs_neg,abs_of_pos hp]
  · left
    have hn' : History.total z L n (J n ζ) (directHistory z F n ζ) ≠ 0 := hn
    have hd := hp.ne'
    have key : sectionPosteriorReport π z F L u (J n ζ) ζ -
        sectionReport π z F (fun x => (∫ y, L y ∂π)⁻¹ * sectionContrast π L u x) (J n ζ) ζ =
        Y n ζ := by
      rw [sectionReport_const_mul]
      simp only [Y,T,sectionPosteriorReport,History.posterior,ite_eq_right hn',sectionReport,
        sectionContrast_integral hL bL hu bu hp,sub_zero,total_sectionContrast]
      field_simp
    rw [mem_ofPred_eq,key] at hζ
    exact hζ

end ParticleReview.Growing
