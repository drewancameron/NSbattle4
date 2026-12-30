module

public import ParticleSectionLimit
public import PosteriorStudentization

/-! # Consistency of the denominator on direct section rows

A consistent event index lies below a fixed larger horizon with high
probability. Uniform total control up to that horizon then applies to
the selected index on the same stream.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Topology
namespace ParticleReview.Growing
open Pool Location

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z L : X → ℝ} {F : ℝ → X → Ω → X} {H : ℝ}

/-- The two fields of `NestedSampling.PosteriorConsistent` on the
direct noise space with its own row law. -/
structure SectionPosteriorConsistent (π : Measure X) (μ : Measure Ω)
    (Y : ∀ n, DirectNoise X Ω n → ℝ) (y : ℝ) : Prop where
  meas : ∀ n, Measurable (Y n)
  tends : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => directLaw π μ n
    {ζ | ε ≤ |Y n ζ - y|}) atTop (𝓝 0)

omit [IsProbabilityMeasure π] [IsProbabilityMeasure μ] in
/-- Transport to the model-specific interface when a simulator is supplied. -/
theorem SectionPosteriorConsistent.comp {Y : ∀ n, DirectNoise X Ω n → ℝ} {y : ℝ}
    (hy : SectionPosteriorConsistent π μ Y y) {d : ℕ} {M : Model d}
    (φ : ∀ n, Noise M.toSamplerData n → DirectNoise X Ω n)
    (hφ : ∀ n, MeasurePreserving (φ n) (runLaw M.toSamplerData n) (directLaw π μ n)) :
    PosteriorConsistent M (fun n ω => Y n (φ n ω)) y := by
  refine ⟨fun n => (hy.meas n).comp (hφ n).measurable,fun ε hε => ?_⟩
  refine (hy.tends ε hε).congr fun n => ?_
  have hs : MeasurableSet {ζ | ε ≤ |Y n ζ - y|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp ((hy.meas n).sub_const y))
  rw [← (hφ n).map_eq,Measure.map_apply (hφ n).measurable hs]
  rfl

namespace SectionRun
variable (S : SectionRun π μ ν D Q z F)
include S

theorem denominator (hL : Measurable L) (bL : ∃ B : ℝ, ∀ x, |L x| ≤ B)
    (J : ∀ n, DirectNoise X Ω n → ℕ) (hJ : SectionConsistent π μ H J)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => (directLaw π μ n).real {ζ |
      ε ≤ |History.total z L n (J n ζ) (directHistory z F n ζ) - ∫ x, L x ∂π|})
      atTop (𝓝 0) := by
  have ht := S.totals hL bL (show 0 ≤ |H|+1 by positivity) hε 0
  simp only [pow_zero,one_mul] at ht
  have he := (hJ.beyond (show H < |H|+1 from
    (le_abs_self _).trans_lt (lt_add_one _))).add ht
  rw [zero_add] at he
  refine squeeze_zero (fun _ => measureReal_nonneg)
    (fun n => (measureReal_mono ?_).trans (measureReal_union_le _ _)) he
  intro ζ hζ
  rcases lt_or_ge (NestedSampling.completed n (|H|+1)) (J n ζ) with h|h
  · exact .inl h
  exact .inr ⟨J n ζ,h,hζ⟩

theorem denominator_consistent (hL : Measurable L) (bL : ∃ B : ℝ, ∀ x, |L x| ≤ B)
    (J : ∀ n, DirectNoise X Ω n → ℕ) (hm : ∀ n, Measurable (J n))
    (hJ : SectionConsistent π μ H J) :
    SectionPosteriorConsistent π μ
      (fun n ζ => History.total z L n (J n ζ) (directHistory z F n ζ)) (∫ x, L x ∂π) := by
  refine ⟨fun n => measurable_row_total S.rank S.draw hL (hm n),fun ε hε => ?_⟩
  simpa [ofReal_measureReal] using
    ENNReal.tendsto_ofReal (S.denominator hL bL J hJ ε hε)

end SectionRun
end ParticleReview.Growing
