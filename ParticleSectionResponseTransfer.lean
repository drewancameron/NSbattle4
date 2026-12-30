module

public import ParticleSectionResponseData
public import ParticleSectionExchange
public import ParticleSectionCellSum

/-! # From an integrated record comparison to the deterministic response

Full cells use exactly the same right endpoints as the exchange of
the projection. Only the final partial cell requires a uniform bound.
The realised cut enters through the uniform discount comparison. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set Filter Topology
namespace ParticleReview.Growing
open Pool Location

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z f : X → ℝ} {F : ℝ → X → Ω → X} {B G : ℝ → X → ℝ} {H K : ℝ}

namespace SectionRun
variable (S : SectionRun π μ ν D Q z F)
include S

/-- Pathwise control including the incomplete final cell. -/
theorem response_transfer_bound (E : SectionEquation D Q z f B H K)
    (hG : ∀ s ∈ Icc 0 H, ∀ x, G s x = Real.exp (-s) * f x + sectionPrimitive B H s x)
    (hu : ∀ n j (ζ : DirectNoise X Ω n),
      |responseStep π μ z F f B H j ζ| ≤ 4 * population n)
    {n : ℕ} (ζ : DirectNoise X Ω n) :
    let J := NestedSampling.completed n H
    |sectionProjection π μ z F (G 0) (sectionCurve G) J ζ -
      sectionProjection π μ z F f (discounted f) J ζ - discountDrift μ z F f J ζ| ≤
      ((∫ s in Ioc 0 H, |responseError π μ z F f B H s ζ|) + 4) /
        Real.sqrt (population n) := by
  intro J
  let u (i : ℕ) := responseStep π μ z F f B H i ζ
  let P (i : ℕ) := sectionPrimitive B H ((i+1:ℝ)/population n)
  let w (i : ℕ) := remainingWeight n (i+1) *
    (directPrediction μ z F f (Slice.past z F i ζ).2 -
      History.liveMean f n i (directHistory z F n ζ))
  let a (i : ℕ) := directPrediction μ z F (P i) (Slice.past z F i ζ).2 -
    inflow π z n i (P i)
  have hn : 0 < population n := by unfold population; positivity
  have hs : (∑ i ∈ Finset.range J, u i) / population n =
      (∑ i ∈ Finset.range J, a i) + ∑ i ∈ Finset.range J, w i := by
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [u, responseStep, responseTime_eq E.horizon (Finset.mem_range.mp hi),
      mul_div_cancel_left₀ _ hn.ne']
    exact add_comm (w i) (a i)
  obtain ⟨hi,he⟩ := S.projection_exchange E.horizon E.mark E.unit E.measurable E.bound hG ζ
  have hlast : |u J| / population n ≤ 4 := (div_le_iff₀ hn).mpr (hu n J ζ)
  have hb := (section_cell_sum n E.horizon hi u).trans (add_le_add le_rfl hlast)
  rw [hs] at hb
  rw [he, discountDrift, ← sub_div, sub_sub, abs_div, abs_of_pos (Real.sqrt_pos.mpr hn)]
  exact div_le_div_of_nonneg_right hb (Real.sqrt_nonneg _)

/-- At one deterministic horizon the integrated approximation in outer
probability suffices for the response of the original completed total. -/
theorem response_transfer (E : SectionEquation D Q z f B H K)
    (hG : ∀ s ∈ Icc 0 H, ∀ x, G s x = Real.exp (-s) * f x + sectionPrimitive B H s x)
    (hu : ∀ n j (ζ : DirectNoise X Ω n),
      |responseStep π μ z F f B H j ζ| ≤ 4 * population n)
    (havg : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (directLaw π μ n).real {ζ |
      ε * Real.sqrt (population n) ≤ ∫ s in Ioc 0 H, |responseError π μ z F f B H s ζ|})
        atTop (𝓝 0)) :
    SectionResponse π μ D Q z F f G (fun n _ => NestedSampling.completed n H) := by
  intro ε hε
  have hp : 0 < ε / 3 := by positivity
  have ht : Tendsto population atTop atTop := by
    unfold population
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hsmall : Tendsto (fun n => 4 / Real.sqrt (population n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp ht)
  have hl := (havg _ hp).add (S.discount_residual_uniform E.mark E.unit E.horizon _ hp)
  rw [zero_add] at hl
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ hl
  filter_upwards [hsmall.eventually_lt_const hp] with n hn
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro ζ hζ
  by_contra h
  have hh := not_or.mp h
  have hr : 0 < Real.sqrt (population n) := Real.sqrt_pos.mpr (by unfold population; positivity)
  have he := (div_lt_iff₀ hr).mpr (not_le.mp hh.1)
  have hd := lt_of_not_ge (fun hs => hh.2 ⟨_,le_rfl,hs⟩)
  have hb := S.response_transfer_bound E hG hu ζ
  rw [add_div] at hb
  simp only [mem_ofPred_eq] at hζ
  dsimp only at hd hb
  exact (not_lt_of_ge hζ) (by
    rw [abs_lt]
    obtain ⟨h₁,h₂⟩ := abs_le.mp hb
    obtain ⟨h₃,h₄⟩ := abs_lt.mp hd
    constructor <;> linarith only [h₁,h₂,h₃,h₄,he,hn])

end SectionRun
end ParticleReview.Growing
