module

public import ParticleIntrinsicSampler
public import ParticleIntrinsicRaw
public import ParticleIntrinsicTail

/-! # Bounded reports and the position posterior on Lomax products

The two scores have identical evidence and opposite strict cuts. Under
the decreasing score the weighted position is bounded, even though the
position itself has a divergent posterior second moment. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
namespace ParticleReview.Intrinsic
open Menu
variable {E Y : Type*} [MeasurableSpace E]
    {π : Measure E} [IsProbabilityMeasure π] {z L u : E → ℝ}
    {m d : ℕ} {M : Model d} {K : Bool → Fin M.T → Kernel E E}
    {a δ : ℝ}

/-- Both marginal laws for the fitted rule and the deterministic reference. -/
theorem Chart.reports [MeasurableEq E] (h : Chart π z L) (D : Lift M π z K)
    (hδ : 0 < δ) (hu : Measurable u) (bu : ∃ U : ℝ, ∀ x, |u x| ≤ U) :
    ∃ t V W : ℝ, D.MixStopped L (reference π z) δ t ∧ 0 ≤ V ∧ 0 ≤ W ∧
      ∀ C, C = h.fitted ∨ C = clock E (reference π z) →
        let R := fun J : ∀ n, TargetNoise M E n → ℕ =>
          Mix.Report (targetLaw M π) (fun n ζ => D.mixed.targetTotal C n ζ (J n ζ) u)
            (∫ x, u x ∂π) V ∧
          Mix.Report (targetLaw M π) (fun n ζ => D.mixed.targetPosterior C L u n ζ (J n ζ))
            ((∫ x, L x * u x ∂π) / (∫ x, L x ∂π)) W
        R (D.mixed.targetIndex C L δ) ∧
        ∀ H : ℕ → ℝ, (∃ b > t, ∀ᶠ n in atTop, b ≤ H n) →
          R (fun n => D.mixed.deadlineIndex C L δ (H n) n) := by
  have hc := h.compare D
  obtain ⟨t,stop⟩ := hc.stopped hδ
  obtain ⟨V,hV,tot⟩ := stop.total_deadline h.measurable_score h.nonneg h.bound hδ hu bu
  obtain ⟨W,hW,post⟩ := stop.posterior_deadline h.measurable_score h.nonneg h.bound hδ hu bu
  refine ⟨t,V,W,stop,hV,hW,fun C he => ?_⟩
  have ht : D.TracksWeight C (reference π z) := he.elim
    (fun e => e.symm ▸ hc.fitted) (fun e => e.symm ▸ hc.reference)
  exact ⟨⟨(tot C ht).1,(post C ht).1⟩,fun H hH => ⟨(tot C ht).2 H hH,(post C ht).2 H hH⟩⟩

theorem down_position (x : ℝ × Y) : down x * position x = up x := by
  have h : 0 ≤ position x := le_max_left _ _
  unfold up down
  field_simp
  ring

theorem up_position (x : ℝ × Y) : up x * position x = down x * position x ^ 2 := by
  rw [← down_position, sq, mul_assoc]

/-- Any at-most-linear physical mark has a bounded numerator for this score. -/
theorem weighted_bound {f : ℝ × Y → ℝ} {C : ℝ}
    (hf : ∀ x, |f x| ≤ C * (1 + position x)) (x : ℝ × Y) :
    |down x * f x| ≤ C := by
  rw [abs_mul,abs_of_pos (down_mem x).1,down,one_div,inv_mul_le_iff₀
    (show 0 < 1 + position x from add_pos_of_pos_of_nonneg zero_lt_one (le_max_left _ _)),mul_comm]
  exact hf x

variable [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]

theorem position_centre :
    Integrable (fun x => down x * position x) (prior ν) ∧
    (∫ x, down x * position x ∂prior ν) / (∫ x, down x ∂prior ν) = 1 := by
  simp_rw [down_position]
  refine ⟨.of_bound measurable_up.aestronglyMeasurable 1
    (ae_of_all _ fun x => (increasing ν).bound x),?_⟩
  rw [up_mean,down_mean]
  norm_num

/-- The same divergent integral rules out both a first moment under the
increasing score and a second moment under the decreasing score. -/
theorem position_divergence :
    (¬ Integrable (fun x => up x * position x) (prior ν)) ∧
    (¬ Integrable (fun x => down x * position x ^ 2) (prior ν)) := by
  simp_rw [up_position]
  exact ⟨lomax_not_integrable_weighted_sq ν,lomax_not_integrable_weighted_sq ν⟩

/-- A fixed positive deadline margin and an at-most-logarithmic upper
bound allow actual bias and variance for the original position estimate. -/
theorem position_reports [MeasurableEq (ℝ × Y)] {hm : 0 < m} (D : Run ν up hm)
    (ha : a ∈ Ioo (0:ℝ) 1) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ C, C = (decreasing ν).fitted ∨
        C = clock _ (reference (prior ν) up) →
      let μ := targetLaw (Plateau.witness m hm) (prior ν)
      let Y := fun (J : ∀ n, TargetNoise (Plateau.witness m hm) (ℝ × Y) n → ℕ) n ζ =>
        D.mixed.targetPosterior C down position n ζ (J n ζ)
      Weighted μ (Y (D.mixed.targetIndex C down (tolerance a))) 1 V ∧
      ∀ H : ℕ → ℝ, (∃ b > -Real.log a, ∀ᶠ n in atTop, b ≤ H n) →
        let J := fun n => D.mixed.deadlineIndex C down (tolerance a) (H n) n
        Weighted μ (Y J) 1 V ∧
        ((∃ j : ℕ, 0 < j ∧ ∀ᶠ n in atTop, H n ≤ (j:ℝ) * Real.log (population n)) →
          Mix.Report μ (Y J) 1 V) := by
  have := D.mixedJoint
  have := D.mixedStable
  have := D.mixedControlled
  have h := decreasing ν
  have stop := h.at_mass D ha
  obtain ⟨V,hV,both⟩ := stop.weighted_uniform measurable_down h.nonneg h.bound
    (tolerance_pos ha) h.positive (down_map ν) measurable_position
    ⟨1, fun x => by rw [down_position]; exact (increasing ν).bound x⟩
  rw [(position_centre ν).2] at both
  refine ⟨V,hV,?_⟩
  rintro C (rfl | rfl)
  · exact both _ (h.compare D).fitted
  · exact both _ (h.compare D).reference

end ParticleReview.Intrinsic
