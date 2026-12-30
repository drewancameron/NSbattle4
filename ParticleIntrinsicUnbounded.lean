module

public import ParticleIntrinsicReports
public import ParticleIntrinsicDenominator
public import ParticleIntrinsicAny

/-! # Unclipped posterior inference at both strict searches

For the decreasing score on the Lomax product, each measurable test
of at most linear growth in the radial variable has a bounded weighted
mark. The first N births control the reciprocal denominator for every
selector, including on streams that never hit the strict criterion. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview.Intrinsic
open Menu

variable {Y : Type*} [MeasurableSpace Y] [MeasurableEq (ℝ × Y)]
    {ν : Measure Y} [IsProbabilityMeasure ν] {m : ℕ} {hm : 0 < m} (D : Run ν up hm)
    {δ t : ℝ} {f : ℝ × Y → ℝ} {B : ℝ}

/-- For every fixed linear-growth test, the original posterior has one
variance across both rules and both searches. No upper deadline is required. -/
theorem linear_reports (hδ : 0 < δ) (stop : D.MixStopped down (reference (prior ν) up) δ t)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ B * (1 + position x)) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ C, C = (decreasing ν).fitted ∨
        C = clock _ (reference (prior ν) up) →
      let μ := targetLaw (Plateau.witness m hm) (prior ν)
      let R := fun J : ∀ n, TargetNoise (Plateau.witness m hm) (ℝ × Y) n → ℕ =>
        Mix.Report μ (fun n ζ => D.mixed.targetPosterior C down f n ζ (J n ζ))
          ((∫ y, down y * f y ∂prior ν) / (∫ y, down y ∂prior ν)) V
      R (D.mixed.targetIndex C down δ) ∧ ∀ H : ℕ → ℝ, (∃ b > t, ∀ᶠ n in atTop, b ≤ H n) →
        R (fun n => D.mixed.deadlineIndex C down δ (H n) n) := by
  have := D.mixedJoint
  have := D.mixedStable
  have := D.mixedControlled
  have h := decreasing ν
  obtain ⟨V,hV,both⟩ := stop.weighted_inverse measurable_down h.nonneg h.bound hδ h.positive
    (by
      intro C J hJ
      refine ⟨Real.exp 40, ?_⟩
      filter_upwards [eventually_ge_atTop 16] with n hn
      have hp : 16 ≤ population n := by
        have h' : (16:ℝ) ≤ n := by exact_mod_cast hn
        unfold population
        linarith
      obtain ⟨hpos,hi,hb⟩ := down_inverse D C n hp (hJ n)
      exact ⟨ae_of_all _ hpos,hi,hb⟩) hf ⟨B,weighted_bound bf⟩
  refine ⟨V,hV,?_⟩
  rintro C (rfl | rfl)
  · exact both _ (h.compare D).fitted
  · exact both _ (h.compare D).reference

/-- For the position with posterior mean one (`position_centre`) and
infinite posterior second moment (`position_divergence`), the reported
estimate has a finite limiting scaled variance. -/
theorem position_raw (hδ : 0 < δ) :
    ∃ t V : ℝ, D.MixStopped down (reference (prior ν) up) δ t ∧ 0 ≤ V ∧
      ∀ C, C = (decreasing ν).fitted ∨ C = clock _ (reference (prior ν) up) →
        let μ := targetLaw (Plateau.witness m hm) (prior ν)
        let R := fun J : ∀ n, TargetNoise (Plateau.witness m hm) (ℝ × Y) n → ℕ =>
          Mix.Report μ (fun n ζ => D.mixed.targetPosterior C down position n ζ (J n ζ)) 1 V
        R (D.mixed.targetIndex C down δ) ∧ ∀ H : ℕ → ℝ, (∃ b > t, ∀ᶠ n in atTop, b ≤ H n) →
          R (fun n => D.mixed.deadlineIndex C down δ (H n) n) := by
  obtain ⟨t,stop⟩ := ((decreasing ν).compare D).stopped hδ
  obtain ⟨V,hV,both⟩ := linear_reports D hδ stop measurable_position (B := 1) (fun x => by
    rw [abs_of_nonneg (show 0 ≤ position x from le_max_left _ _),one_mul]
    exact le_add_of_nonneg_left zero_le_one)
  rw [(position_centre ν).2] at both
  exact ⟨t,V,stop,hV,both⟩

end ParticleReview.Intrinsic
