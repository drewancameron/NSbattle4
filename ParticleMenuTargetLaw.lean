module

public import ParticleMenuTracking
public import ParticleMenuNumbersTransfer
public import ParticleMenuLaw
public import ParticleMenuRatio
public import ParticleMenuMoments
public import ParticleMenuTargetChoice

/-! # Native Gaussian limits at consistent indices

A nonempty family of selectors whose lifts follow one oracle has a common
limiting variance at any given time. Each reporting index can depend on
the entire native noise stream, provided it is measurable and consistent.
For finite menus a grid-stable clock supplies the witness. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview.Menu.Lift
variable {d : ℕ} {E : Type*} [MeasurableSpace E] {ι : Type}
  {M : Model d} {π : Measure E} {z : E → ℝ} {K : ι → Fin M.T → Kernel E E}
  (D : Lift M π z K) {i : ℝ → ι} {L u : E → ℝ} {t B U : ℝ}

private theorem mean_encode (hu : Measurable u) :
    (∫ x, (u ∘ D.encode) x ∂M.prior) = ∫ y, u y ∂π := by
  conv_rhs => rw [← D.map_prior,
    integral_map D.measurable_encode.aemeasurable hu.aestronglyMeasurable]
  rfl

private theorem consistent_inputs {J : ∀ n, TargetNoise M E n → ℕ}
    (hJ : ∀ n, Measurable (J n))
    (hc : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => targetLaw M π n
      {ζ | ε ≤ |(J n ζ : ℝ) / population n - t|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |(J n (D.inputs n ω) : ℝ) / population n - t|}) atTop (𝓝 0) := by
  intro ε hε
  refine (hc ε hε).congr fun n => ?_
  have hm : MeasurableSet {ζ | ε ≤ |(J n ζ : ℝ) / population n - t|} :=
    measurableSet_le measurable_const
      ((show Measurable (fun j : ℕ => |(j:ℝ) / population n - t|) from .of_discrete).comp (hJ n))
  exact ((D.measurePreserving_inputs n).measure_preimage hm.nullMeasurableSet).symm

section General
variable [MeasurableSpace ι] [MeasurableEq E] [IsProbabilityMeasure π]

/-- A common Gaussian limit for completed totals of a bounded signed mark. -/
theorem total_limit_of_common [D.Joint] [D.Stable]
    {Q : Selector E ι → Prop} (h : D.Common Q) (ht : 0 ≤ t)
    (hu : Measurable u) (bu : ∀ y, |u y| ≤ U) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ C, Q C →
      ∀ J : ∀ n, TargetNoise M E n → ℕ, (∀ n, Measurable (J n)) →
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n => targetLaw M π n
        {ζ | ε ≤ |(J n ζ : ℝ) / population n - t|}) atTop (𝓝 0)) →
      TendstoInDistribution (fun n ζ => Real.sqrt (population n) *
        (D.targetTotal C n ζ (J n ζ) u - ∫ y, u y ∂π))
        atTop id (targetLaw M π) (gaussianReal 0 V.toNNReal) := by
  obtain ⟨O,⟨C₀,h₀⟩,follows⟩ := h
  obtain ⟨V,hV,both⟩ := menuTotalCLT M O (follows C₀ h₀) ht
    (hu.comp D.measurable_encode) (fun x => bu (D.encode x))
  refine ⟨V,hV,?_⟩
  intro C hC J hJ hc
  have hA := follows C hC
  have hX := both (D.rule C) hA (fun n ω => J n (D.inputs n ω))
    (fun n => (hJ n).comp (D.measurePreserving_inputs n).measurable)
    (D.consistent_inputs hJ hc)
  refine D.transfer_clt C (fun n =>
    ((D.measurable_targetTotal_index C hu (hJ n)).sub_const _).const_mul _) ?_ hX
  intro n ω h
  rw [h.total, D.mean_encode hu]

/-- A common posterior limit with the original target prior in both
integrals. The bounded denominator mark needs a positive prior mean. -/
theorem posterior_limit_of_common [D.Joint] [D.Stable]
    {Q : Selector E ι → Prop} (h : D.Common Q) (ht : 0 ≤ t)
    (hL : Measurable L) (bL : ∀ y, |L y| ≤ B) (hm : 0 < ∫ y, L y ∂π)
    (hu : Measurable u) (bu : ∀ y, |u y| ≤ U) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ C, Q C →
      ∀ J : ∀ n, TargetNoise M E n → ℕ, (∀ n, Measurable (J n)) →
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n => targetLaw M π n
        {ζ | ε ≤ |(J n ζ : ℝ) / population n - t|}) atTop (𝓝 0)) →
      TendstoInDistribution (fun n ζ => Real.sqrt (population n) *
        (D.targetPosterior C L u n ζ (J n ζ) -
          (∫ y, L y * u y ∂π) / (∫ y, L y ∂π)))
        atTop id (targetLaw M π) (gaussianReal 0 V.toNNReal) := by
  obtain ⟨O,⟨C₀,h₀⟩,follows⟩ := h
  have hm' : 0 < ∫ x, (L ∘ D.encode) x ∂M.prior := by rwa [D.mean_encode hL]
  obtain ⟨V,hV,both⟩ := menuPosteriorCLT M O (follows C₀ h₀) ht
    (hL.comp D.measurable_encode) (fun x => bL (D.encode x)) hm'
    (hu.comp D.measurable_encode) (fun x => bu (D.encode x))
  refine ⟨V,hV,?_⟩
  intro C hC J hJ hc
  have hA := follows C hC
  have hX := both (D.rule C) hA (fun n ω => J n (D.inputs n ω))
    (fun n => (hJ n).comp (D.measurePreserving_inputs n).measurable)
    (D.consistent_inputs hJ hc)
  refine D.transfer_clt C (fun n =>
    ((D.measurable_targetPosterior_index C hL hu (hJ n)).sub_const _).const_mul _) ?_ hX
  intro n ω h
  rw [h.posterior, D.mean_encode hL, ← D.mean_encode (u := fun y => L y * u y) (hL.mul hu)]
  rfl

end General

variable [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [MeasurableEq E] [IsProbabilityMeasure π] [Nonempty ι]

theorem total_limit (hi : Measurable i) (hg : GridStable i) (ht : 0 ≤ t)
    (hu : Measurable u) (bu : ∀ y, |u y| ≤ U) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ C : Selector E ι, D.Chooses C i →
      ∀ J : ∀ n, TargetNoise M E n → ℕ, (∀ n, Measurable (J n)) →
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n => targetLaw M π n
        {ζ | ε ≤ |(J n ζ : ℝ) / population n - t|}) atTop (𝓝 0)) →
      TendstoInDistribution (fun n ζ => Real.sqrt (population n) *
        (D.targetTotal C n ζ (J n ζ) u - ∫ y, u y ∂π))
        atTop id (targetLaw M π) (gaussianReal 0 V.toNNReal) :=
  D.total_limit_of_common (D.common_of_gridStable hi hg) ht hu bu

theorem posterior_limit (hi : Measurable i) (hg : GridStable i) (ht : 0 ≤ t)
    (hL : Measurable L) (bL : ∀ y, |L y| ≤ B) (hm : 0 < ∫ y, L y ∂π)
    (hu : Measurable u) (bu : ∀ y, |u y| ≤ U) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ C : Selector E ι, D.Chooses C i →
      ∀ J : ∀ n, TargetNoise M E n → ℕ, (∀ n, Measurable (J n)) →
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n => targetLaw M π n
        {ζ | ε ≤ |(J n ζ : ℝ) / population n - t|}) atTop (𝓝 0)) →
      TendstoInDistribution (fun n ζ => Real.sqrt (population n) *
        (D.targetPosterior C L u n ζ (J n ζ) -
          (∫ y, L y * u y ∂π) / (∫ y, L y ∂π)))
        atTop id (targetLaw M π) (gaussianReal 0 V.toNNReal) :=
  D.posterior_limit_of_common (D.common_of_gridStable hi hg) ht hL bL hm hu bu

end ParticleReview.Menu.Lift
