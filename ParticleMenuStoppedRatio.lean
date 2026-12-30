module

public import ParticleMenuStoppedTotal
public import ParticleMenuRatio
public import ParticleMenuRatioMoments

/-! # Actual moments of the native stopped posterior

The ratio is evaluated at the first strict post-replacement hit of the
likelihood, using the initial cloud if the search misses. A vanishing
denominator gives a zero report. The coupling transports the ratio law
on each row, including these exceptional cases. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set NestedSampling
open scoped Topology
namespace ParticleReview.Menu.Lift
variable {d : ℕ} {M : Model d} {E : Type*} [MeasurableSpace E] [MeasurableEq E]
    {ι : Type} [MeasurableSpace ι]
    {π : Measure E} [IsProbabilityMeasure π] {z L u : E → ℝ} {K : ι → Fin M.T → Kernel E E}
    (D : Lift M π z K) {i : ℝ → ι} {B U δ t : ℝ}

/-- The same variance governs the Gaussian limit and the actual scaled
variance for every eligible selector following the common oracle. -/
theorem stopped_posterior_of_common [D.Joint] [D.Stable]
    {Q : Selector E ι → Prop} (h : D.Common Q)
    (hL : Measurable L) (h0 : ∀ y, 0 ≤ L y) (hb : ∀ y, |L y| ≤ B)
    (hδ : 0 < δ) (ht : 0 < t) (heq : zeroGapCentre M (L ∘ D.encode) δ t = 0)
    (hl : ∀ s, 0 ≤ s → s < t → 0 < zeroGapCentre M (L ∘ D.encode) δ s)
    (hr : ∀ s, t < s → zeroGapCentre M (L ∘ D.encode) δ s < 0)
    (hm : 0 < ∫ x, (L ∘ D.encode) x ∂M.prior) (hu : Measurable u) (bu : ∀ y, |u y| ≤ U) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ C, Q C →
      let Y := fun n ζ => D.targetPosterior C L u n ζ (D.targetIndex C L δ n ζ)
      (∀ n, Measurable (Y n)) ∧
      TendstoInDistribution (fun n ζ => Real.sqrt (population n) *
        (Y n ζ - (∫ y, L y * u y ∂π) / (∫ y, L y ∂π)))
        atTop id (targetLaw M π) (gaussianReal 0 V.toNNReal) ∧
      Tendsto (fun n => Real.sqrt (population n) *
        ((∫ ζ, Y n ζ ∂targetLaw M π n) - (∫ y, L y * u y ∂π) / (∫ y, L y ∂π))) atTop (𝓝 0) ∧
      Tendsto (fun n => population n * variance (Y n) (targetLaw M π n)) atTop (𝓝 V) := by
  obtain ⟨O,⟨C₀,h₀⟩,follows⟩ := h
  let f := L ∘ D.encode
  let g := u ∘ D.encode
  let c := (∫ x, f x * g x ∂M.prior) / (∫ x, f x ∂M.prior)
  have hf : Measurable f := hL.comp D.measurable_encode
  have hf0 : ∀ x, 0 ≤ f x := fun x => h0 _
  have bf : ∀ x, |f x| ≤ B := fun x => hb _
  have hgu : Measurable g := hu.comp D.measurable_encode
  have bg : ∀ x, |g x| ≤ U := fun x => bu _
  obtain ⟨V,hV,both⟩ := menuPosteriorCLT M O (follows C₀ h₀) ht.le
    hf bf hm hgu bg
  refine ⟨V,hV,?_⟩
  intro C hC Y
  let A := D.rule C
  have ha := follows C hC
  have hclt := both A ha (A.zeroIndex f δ) (A.measurable_zeroIndex hf δ)
    (A.menuZeroIndex_lln ha.moments hf hf0 bf hδ ht heq hl hr)
  have hY : ∀ n, Measurable (Y n) := D.measurable_targetPosterior_targetIndex C hL hL hu δ
  have hid (n) : IdentDistrib (fun ω => A.zeroPosterior f g n ω (A.zeroIndex f δ n ω)) (Y n)
      (runLaw M.toSamplerData n) (targetLaw M π n) :=
    D.transfer_identDistrib C (hY n) (fun _ h => h.stoppedPosterior L u δ)
  obtain ⟨hmean,hvar⟩ := A.menuPosterior_bias_variance ha.moments hf hf0 bf hδ ht heq hl hr
    hgu bg hm hV hclt
  rw [← D.integral_comp (u := fun y => L y * u y) (hL.mul hu), ← D.integral_comp hL]
  refine ⟨hY,?_,hmean.congr ?_,hvar.congr ?_⟩
  · refine D.transfer_clt C (fun n => measurable_const.mul ((hY n).sub measurable_const)) ?_ hclt
    intro n ω h
    exact congrArg (fun y => Real.sqrt (population n) * (y - c)) (h.stoppedPosterior L u δ)
  · exact fun n => congrArg (fun y => Real.sqrt (population n) * (y - c)) (hid n).integral_eq
  · exact fun n => congrArg (fun y => (population n : ℝ) * y) (hid n).variance_eq

variable [Fintype ι] [Nonempty ι] [MeasurableSingletonClass ι]

theorem stopped_posterior (hi : Measurable i) (hg : GridStable i)
    (hL : Measurable L) (h0 : ∀ y, 0 ≤ L y) (hb : ∀ y, |L y| ≤ B)
    (hδ : 0 < δ) (ht : 0 < t) (heq : zeroGapCentre M (L ∘ D.encode) δ t = 0)
    (hl : ∀ s, 0 ≤ s → s < t → 0 < zeroGapCentre M (L ∘ D.encode) δ s)
    (hr : ∀ s, t < s → zeroGapCentre M (L ∘ D.encode) δ s < 0)
    (hm : 0 < ∫ x, (L ∘ D.encode) x ∂M.prior) (hu : Measurable u) (bu : ∀ y, |u y| ≤ U) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ C, D.Chooses C i →
      let Y := fun n ζ => D.targetPosterior C L u n ζ (D.targetIndex C L δ n ζ)
      (∀ n, Measurable (Y n)) ∧
      TendstoInDistribution (fun n ζ => Real.sqrt (population n) *
        (Y n ζ - (∫ y, L y * u y ∂π) / (∫ y, L y ∂π)))
        atTop id (targetLaw M π) (gaussianReal 0 V.toNNReal) ∧
      Tendsto (fun n => Real.sqrt (population n) *
        ((∫ ζ, Y n ζ ∂targetLaw M π n) - (∫ y, L y * u y ∂π) / (∫ y, L y ∂π))) atTop (𝓝 0) ∧
      Tendsto (fun n => population n * variance (Y n) (targetLaw M π n)) atTop (𝓝 V) :=
  D.stopped_posterior_of_common (D.common_of_gridStable hi hg) hL h0 hb hδ ht heq hl hr hm hu bu

end ParticleReview.Menu.Lift
