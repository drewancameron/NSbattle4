module

public import ParticleFineRectangles

/-! # From strict lower tails to a scalar weak limit -/

@[expose] public section
open MeasureTheory Filter Topology Set
namespace ParticleReview.Shrinking

/-- A one-dimensional specialization of the rectangle criterion.
The lower tails are assumed to converge even at atoms. -/
theorem band_of_Iio {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X : ∀ n, Ω n → ℝ) (hX : ∀ n, Measurable (X n))
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h : ∀ a : ℝ, Tendsto (fun n => (μ n).real {ω | X n ω < a}) atTop (𝓝 (ν.real (Iio a)))) :
    TendstoInDistribution X atTop id μ ν := by
  have hp : TendstoInDistribution (fun n ω => (X n ω,(0:ℝ))) atTop id μ
      (ν.prod (Measure.dirac 0)) := by
    refine fine_joint μ X (fun _ _ => 0) hX (fun _ => measurable_const) _ _ ?_
    intro a b
    have hb : (Measure.dirac (0:ℝ)).real (Iio b) = if 0 < b then 1 else 0 := by
      rw [Measure.real,Measure.dirac_apply' _ measurableSet_Iio]
      by_cases hl : 0 < b <;> simp [indicator,hl]
    rw [hb]
    by_cases hl : 0 < b
    · simpa only [hl,and_true,ite_true,mul_one] using h a
    · simp [hl]
  have hx := hp.continuous_comp continuous_fst
  refine ⟨hx.forall_aemeasurable,aemeasurable_id,?_⟩
  simpa only [Function.comp_def,id_eq,Measure.map_fst_prod,measure_univ,
    one_smul,Measure.map_id] using hx.tendsto

end ParticleReview.Shrinking
