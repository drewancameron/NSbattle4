module

public import ParticleSectionConcentration

/-! # Continuous reference values for records and cuts

At each event time j/N the same record event controls the normalised
historical sum and the maximum rank before the next replacement.
-/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Filter Topology
namespace ParticleReview.Growing
open Pool

variable {X Ω : Type} [MeasurableSpace X] {π : Measure X}
    {z f : X → ℝ} {F : ℝ → X → Ω → X} {n j : ℕ} {H A : ℝ}
    {ζ : DirectNoise X Ω n}

theorem RecordGood.centered [IsProbabilityMeasure π] (hg : RecordGood π z F f n H A ζ)
    (hz : Measurable z) (hu : π.map z = unitDraw) (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 1) (hH : 0 ≤ H) (hj : j ≤ NestedSampling.completed n H) :
    |recordSum z f (Slice.past z F j ζ) / population n -
      sectionCenter π z (j / population n) f| ≤
      recordRadius n H A / population n + 2 * (H+1) * H / population n := by
  have hn : 0 < population n := by unfold population; positivity
  refine (abs_sub_le _ (fluid π z n j f / population n) _).trans
    (add_le_add ?_ (fluid_gap hz hu hf hb hH hj))
  rw [← sub_div, abs_div, abs_of_pos hn]
  exact div_le_div_of_nonneg_right (hg j hj).1 hn.le

theorem RecordGood.cutoff (hg : RecordGood π z F f n H A ζ)
    (hH : 0 ≤ H) (hj : j ≤ NestedSampling.completed n H) (o : OrderCode n) :
    |cut z (Slice.past z F j ζ).2 o - Real.exp (-(j:ℝ) / population n)| ≤
      (3 * recordRadius n H A + 1 + H) / population n := by
  have hn : 0 < population n := by unfold population; positivity
  rw [add_div]
  exact (abs_sub_le _ (radius n j) _).trans
    (add_le_add ((le_div_iff₀ hn).mpr ((hg j hj).2 o)) (radius_gap hH hj))

private theorem const_div_population (c : ℝ) :
    Tendsto (fun n => c / population n) atTop (𝓝 0) := by
  have hN : Tendsto (fun n : ℕ => population n) atTop atTop := by
    unfold population
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
    (tendsto_inv_atTop_zero.comp hN).const_mul c

theorem centered_small (hH : 0 ≤ H) (A : ℝ) :
    Tendsto (fun n => recordRadius n H A / population n + 2 * (H+1) * H / population n)
      atTop (𝓝 0) := by
  simpa only [add_zero] using
    (recordRadius_small hH A).add (const_div_population (2 * (H+1) * H))

theorem cutoff_small (hH : 0 ≤ H) (A : ℝ) :
    Tendsto (fun n => (3 * recordRadius n H A + 1 + H) / population n)
      atTop (𝓝 0) := by
  simpa only [add_div, mul_div_assoc, mul_zero, add_zero] using
    (((recordRadius_small hH A).const_mul 3).add (const_div_population 1)).add
      (const_div_population H)

end ParticleReview.Growing
