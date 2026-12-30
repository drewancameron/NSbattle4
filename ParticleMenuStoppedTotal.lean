module

public import ParticleMenuCrossing
public import ParticleMenuTargetChoice
public import ParticleMenuMoments
public import ParticleMenuLaw

/-! # Native reports, including their actual moments

An equality of laws on each row transports the bias and variance statements.
The first-hit convention gives a total even on streams with no strict hit.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set NestedSampling
open scoped Topology
namespace ParticleReview.Menu.Lift
variable {d : ℕ} {M : Model d} {E : Type*} [MeasurableSpace E] [MeasurableEq E]
    {ι : Type} [MeasurableSpace ι]
    {π : Measure E} [IsProbabilityMeasure π] {z L u : E → ℝ} {K : ι → Fin M.T → Kernel E E}
    (D : Lift M π z K) {i : ℝ → ι} {B U δ t : ℝ}

/-- One variance for every selector in a nonempty class following
the same oracle. The observation mark can have either sign. -/
theorem stopped_total_of_common [D.Joint] [D.Stable]
    {Q : Selector E ι → Prop} (h : D.Common Q)
    (hL : Measurable L) (h0 : ∀ y, 0 ≤ L y) (hb : ∀ y, |L y| ≤ B)
    (hδ : 0 < δ) (ht : 0 < t) (heq : zeroGapCentre M (L ∘ D.encode) δ t = 0)
    (hl : ∀ s, 0 ≤ s → s < t → 0 < zeroGapCentre M (L ∘ D.encode) δ s)
    (hr : ∀ s, t < s → zeroGapCentre M (L ∘ D.encode) δ s < 0)
    (hu : Measurable u) (bu : ∀ y, |u y| ≤ U) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ C, Q C →
      let Y := fun n ζ => D.targetTotal C n ζ (D.targetIndex C L δ n ζ) u
      (∀ n, Measurable (Y n)) ∧
      TendstoInDistribution (fun n ζ => Real.sqrt (population n) * (Y n ζ - ∫ y, u y ∂π))
        atTop id (targetLaw M π) (gaussianReal 0 V.toNNReal) ∧
      Tendsto (fun n => Real.sqrt (population n) *
        ((∫ ζ, Y n ζ ∂targetLaw M π n) - ∫ y, u y ∂π)) atTop (𝓝 0) ∧
      Tendsto (fun n => population n * variance (Y n) (targetLaw M π n)) atTop (𝓝 V) := by
  obtain ⟨O,⟨C₀,h₀⟩,follows⟩ := h
  let f := L ∘ D.encode
  let g := u ∘ D.encode
  have hf : Measurable f := hL.comp D.measurable_encode
  have hf0 : ∀ x, 0 ≤ f x := fun x => h0 _
  have bf : ∀ x, |f x| ≤ B := fun x => hb _
  have hgu : Measurable g := hu.comp D.measurable_encode
  have bg : ∀ x, |g x| ≤ U := fun x => bu _
  obtain ⟨V,hV,both⟩ := menuTotalCLT M O (follows C₀ h₀) ht.le hgu bg
  refine ⟨V,hV,?_⟩
  intro C hC Y
  let A := D.rule C
  have ha := follows C hC
  have hclt := both A ha (A.zeroIndex f δ) (A.measurable_zeroIndex hf δ)
    (A.menuZeroIndex_lln ha.moments hf hf0 bf hδ ht heq hl hr)
  have hm : ∀ n, Measurable (Y n) := D.measurable_targetTotal_targetIndex C hL hu δ
  have hid (n) : IdentDistrib (A.zeroObserved f δ g n) (Y n)
      (runLaw M.toSamplerData n) (targetLaw M π n) :=
    D.transfer_identDistrib C (hm n) (fun _ h => h.stoppedTotal L u δ)
  obtain ⟨hmean,hvar⟩ := A.menuZero_bias_variance ha.moments hf hf0 bf hδ ht heq hl hr
    hgu bg hV hclt
  rw [← D.integral_comp hu]
  refine ⟨hm,?_,hmean.congr ?_,hvar.congr ?_⟩
  · refine D.transfer_clt C (fun n => measurable_const.mul ((hm n).sub measurable_const)) ?_ hclt
    intro n ω h
    exact congrArg (fun y => Real.sqrt (population n) * (y - ∫ x, g x ∂M.prior))
      (h.stoppedTotal L u δ)
  · exact fun n => congrArg (fun y => Real.sqrt (population n) * (y - ∫ x, g x ∂M.prior))
      (hid n).integral_eq
  · exact fun n => congrArg (fun y => (population n : ℝ) * y) (hid n).variance_eq

variable [Fintype ι] [Nonempty ι] [MeasurableSingletonClass ι]

theorem stopped_total (hi : Measurable i) (hg : GridStable i)
    (hL : Measurable L) (h0 : ∀ y, 0 ≤ L y) (hb : ∀ y, |L y| ≤ B)
    (hδ : 0 < δ) (ht : 0 < t) (heq : zeroGapCentre M (L ∘ D.encode) δ t = 0)
    (hl : ∀ s, 0 ≤ s → s < t → 0 < zeroGapCentre M (L ∘ D.encode) δ s)
    (hr : ∀ s, t < s → zeroGapCentre M (L ∘ D.encode) δ s < 0)
    (hu : Measurable u) (bu : ∀ y, |u y| ≤ U) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ C, D.Chooses C i →
      let Y := fun n ζ => D.targetTotal C n ζ (D.targetIndex C L δ n ζ) u
      (∀ n, Measurable (Y n)) ∧
      TendstoInDistribution (fun n ζ => Real.sqrt (population n) * (Y n ζ - ∫ y, u y ∂π))
        atTop id (targetLaw M π) (gaussianReal 0 V.toNNReal) ∧
      Tendsto (fun n => Real.sqrt (population n) *
        ((∫ ζ, Y n ζ ∂targetLaw M π n) - ∫ y, u y ∂π)) atTop (𝓝 0) ∧
      Tendsto (fun n => population n * variance (Y n) (targetLaw M π n)) atTop (𝓝 V) :=
  D.stopped_total_of_common (D.common_of_gridStable hi hg) hL h0 hb hδ ht heq hl hr hu bu

end ParticleReview.Menu.Lift
