module

public import ParticleSectionJointCoordinate
public import ParticleSectionJointRatio
public import ParticleSectionResponseProjection

/-! # Comparison with a fixed projection at a consistent index

The two reports and the projection use the same direct noise. The comparison
in probability needs no rate for the index error or upper tail.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Topology Set
namespace ParticleReview.Growing
open Pool Location

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z L f : X → ℝ} {F : ℝ → X → Ω → X} {H : ℝ}
    {J : ∀ n, DirectNoise X Ω n → ℕ}

private theorem probability_chain {A B C : ∀ n, DirectNoise X Ω n → ℝ}
    {ε : ℝ}
    (ha : Tendsto (fun n => (directLaw π μ n).real {ζ | ε/2 ≤ |A n ζ - B n ζ|}) atTop (𝓝 0))
    (hb : Tendsto (fun n => (directLaw π μ n).real {ζ | ε/2 ≤ |B n ζ - C n ζ|}) atTop (𝓝 0)) :
    Tendsto (fun n => (directLaw π μ n).real {ζ | ε ≤ |A n ζ - C n ζ|}) atTop (𝓝 0) := by
  have hh := ha.add hb
  rw [add_zero] at hh
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n =>
    (measureReal_mono ?_).trans (measureReal_union_le _ _)) hh
  intro ζ hζ
  by_contra h
  simp only [mem_union,mem_ofPred_eq,not_or,not_le] at h
  exact not_lt.mpr hζ ((abs_sub_le _ (B n ζ) _).trans_lt
    ((add_lt_add h.1 h.2).trans_eq (add_halves ε)))

namespace SectionRun
variable (S : SectionRun π μ ν D Q z F)
include S

private theorem bounded_window (hH : 0 ≤ H) (hf : Measurable f)
    (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) (hJ : SectionConsistent π μ H J) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => (directLaw π μ n).real {ζ |
      ε ≤ |sectionReport π z F f (J n ζ) ζ -
        sectionReport π z F f (NestedSampling.completed n H) ζ|}) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := hb
  let c := max 1 C
  have hc : 0 < c := zero_lt_one.trans_le (le_max_left _ _)
  let g (x) := f x / c
  have hg (x) : |g x| ≤ 1 := by
    rw [show g x = _ / c from rfl,abs_div,abs_of_pos hc]
    exact div_le_one_of_le₀ ((hC x).trans (le_max_right _ _)) hc.le
  have hf' : (fun x => c * g x) = f := funext fun x => mul_div_cancel₀ _ hc.ne'
  rw [← hf']
  simp_rw [sectionReport_const_mul,← mul_sub,abs_mul,abs_of_pos hc,← div_le_iff₀' hc]
  exact S.total_window hH (hf.div_const c) hg hJ _ (div_pos hε hc)

/-- Equation (6) with a consistent random index on the report side. -/
theorem total_projection_index (hH : 0 ≤ H) (hf : Measurable f)
    (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) (_hm : ∀ n, Measurable (J n))
    (hJ : SectionConsistent π μ H J) (ε : ℝ) (hε : 0 < ε) :
    let G := sectionBackwardCurve D Q z f H
    Tendsto (fun n => (directLaw π μ n).real {ζ |
      ε ≤ |sectionReport π z F f (J n ζ) ζ -
        sectionProjection π μ z F (G 0) (sectionCurve G) (NestedSampling.completed n H) ζ|})
      atTop (𝓝 0) := by
  exact probability_chain (ε := ε) (S.bounded_window hH hf hb hJ _ (half_pos hε))
    (S.total_projection hH hf hb _ (half_pos hε))

/-- Posterior coordinates use the projection of their normalised contrast. -/
theorem coordinate_projection_index (hH : 0 ≤ H) (hL : Measurable L)
    (bL : ∃ C : ℝ, ∀ x, |L x| ≤ C) (hd : 0 < ∫ x, L x ∂π) (q : SectionCoordinate X)
    (hm : ∀ n, Measurable (J n)) (hJ : SectionConsistent π μ H J) (ε : ℝ) (hε : 0 < ε) :
    let G := sectionBackwardCurve D Q z (q.effective π L) H
    Tendsto (fun n => (directLaw π μ n).real {ζ |
      ε ≤ |q.value π z L (J n ζ) (directHistory z F n ζ) -
        sectionProjection π μ z F (G 0) (sectionCurve G) (NestedSampling.completed n H) ζ|})
      atTop (𝓝 0) := by
  have ht := S.total_projection_index hH (q.measurable_effective π hL)
    (q.bounded_effective π bL) hm hJ
  cases q with
  | total _ _ _ => exact ht ε hε
  | posterior u hu bu =>
    refine probability_chain (ε := ε) ?_ (ht _ (half_pos hε))
    exact (ENNReal.tendsto_toReal_zero_iff (fun _ => measure_ne_top _ _)).mpr
      (S.posterior_linearize hH hL bL hu bu hd hm hJ _ (half_pos hε))

end SectionRun
end ParticleReview.Growing
