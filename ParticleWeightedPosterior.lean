module

public import ParticleWeightedTotal
public import ParticleIntrinsicRatio

/-! # The original posterior from a root-scale approximation of its numerator

An approximation for the numerator mark gives one for the normalised
contrast by linearity. The score is bounded. At the random reporting
index its total is consistent, so the zero fallback is asymptotically
negligible. Neither the numerator nor the ratio is clipped. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling Filter Topology
namespace ParticleReview.Intrinsic
open Menu

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {m : ℕ} {hm : 0 < m} {D : Run ν down hm} {δ t H : ℝ} {u : ℝ × Y → ℝ}

theorem RootApprox.contrast (ha : RootApprox D H (fun x => up x * u x)) :
    let Z := ∫ x, up x ∂prior ν
    let c := (∫ x, up x * u x ∂prior ν) / Z
    let g := fun x => up x * (u x - c) / Z
    RootApprox D H g ∧ (∫ x, g x ∂prior ν) = 0 := by
  intro Z c g
  have hh : RootApprox D H up := .bounded measurable_up ⟨1,(increasing ν).bound⟩
  have hz : 0 < Z := (increasing ν).positive
  constructor
  · have he : g = fun x => Z⁻¹ * (up x * u x + -c * up x) := by
      funext x
      unfold g
      ring
    rw [he]
    exact (ha.add (hh.scale (-c))).scale Z⁻¹
  simp only [g,mul_sub]
  rw [integral_div,integral_sub ha.2.1 (hh.2.1.mul_const _),integral_mul_const]
  change ((_ - Z * c) / Z) = 0
  unfold c
  rw [mul_div_cancel₀ _ hz.ne',sub_self,zero_div]

variable [MeasurableEq (ℝ × Y)]

theorem RootApprox.posterior (ha : RootApprox D H (fun x => up x * u x))
    (hu : Measurable u) (hδ : 0 < δ)
    (stop : D.MixStopped up (reference (prior ν) down) δ t) (ht : t < H) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ C, D.TracksWeight C (reference (prior ν) down) →
      let R := fun J : ∀ n, TargetNoise (Plateau.witness m hm) (ℝ × Y) n → ℕ =>
        TendstoInDistribution (fun n ζ => Real.sqrt (population n) *
          (D.mixed.targetPosterior C up u n ζ (J n ζ) -
            (∫ y, up y * u y ∂prior ν) / (∫ y, up y ∂prior ν)))
          atTop id (targetLaw (Plateau.witness m hm) (prior ν)) (gaussianReal 0 V.toNNReal)
      R (D.mixed.targetIndex C up δ) ∧ ∀ b : ℕ → ℝ, (∃ a > t, ∀ᶠ n in atTop, a ≤ b n) →
        R (fun n => D.mixed.deadlineIndex C up δ (b n) n) := by
  have := D.mixedJoint
  have := D.mixedStable
  have := D.mixedControlled
  have h := increasing ν
  obtain ⟨hg,hzero⟩ := ha.contrast
  obtain ⟨V,hV,contrast⟩ := hg.total hδ stop ht
  obtain ⟨_,_,denominator⟩ := stop.total_deadline measurable_up h.nonneg h.bound hδ
    measurable_up ⟨_,h.bound⟩
  refine ⟨V,hV,fun C hC => ?_⟩
  obtain ⟨c1,c2⟩ := contrast C hC
  obtain ⟨d1,d2⟩ := denominator C hC
  simp only [hzero,sub_zero] at c1 c2
  have hj := D.mixed.measurable_targetIndex C measurable_up δ
  refine ⟨Lift.weak_weighted_ratio C measurable_up hu h.positive rfl _ hj
    (fun n => D.mixed.measurable_targetTotal_index C hg.1 (hj n)) c1 d1,fun b hb => ?_⟩
  have hj' := fun n => D.mixed.measurable_deadlineIndex C measurable_up δ (b n) n
  exact Lift.weak_weighted_ratio C measurable_up hu h.positive rfl _ hj'
    (fun n => D.mixed.measurable_targetTotal_index C hg.1 (hj' n)) (c2 b hb) (d2 b hb)

end ParticleReview.Intrinsic
