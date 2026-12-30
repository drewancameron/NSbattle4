module

public import ParticleMenuCrossing
public import ParticleMenuNumbersTransfer
public import ParticleMenuTracking

/-! # Native first strict hits for families of predictable selectors

Consistency and vanishing miss probability use the uniform record and
moving-cut moment bounds. The selector can use the whole labelled cloud
and fresh deletion order. It need not converge to a deterministic choice. -/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory ProbabilityTheory Filter Topology
namespace ParticleReview.Menu.Lift

variable {d : ℕ} {M : Model d} {E : Type*} [MeasurableSpace E]
    {ι : Type} [MeasurableSpace ι]
    {π : Measure E} {z L : E → ℝ} {K : ι → Fin M.T → Kernel E E}
    (D : Lift M π z K) (C : Selector E ι) {B a δ t : ℝ}

/-- The input needed by the hit and deadline arguments, before any
tracking condition is imposed on the selector. -/
class Controlled [D.Joint] : Prop where
  moments : ∀ (C : Selector E ι) (H : ℝ), 0 ≤ H → (D.rule C).RecordCutMoments H

instance finiteControlled [Fintype ι] [Nonempty ι] [MeasurableSingletonClass ι] :
    D.Controlled where
  moments C H hH := by
    obtain ⟨E,hsel⟩ := D.rule_inputs C H
    exact (D.rule C).menu_recordCut_moments _ E hsel hH

variable [D.Joint] [D.Controlled]

theorem rule_recordCut_moments (H : ℝ) (hH : 0 ≤ H) : (D.rule C).RecordCutMoments H :=
  Controlled.moments C H hH

variable [D.Stable] [MeasurableEq E]

section Crossing
variable (hL : Measurable L) (h0 : ∀ y, 0 ≤ L y) (hb : ∀ y, |L y| ≤ B)
    (hδ : 0 < δ) (ht : 0 < t) (heq : zeroGapCentre M (L ∘ D.encode) δ t = 0)
    (hl : ∀ s, 0 ≤ s → s < t → 0 < zeroGapCentre M (L ∘ D.encode) δ s)
    (hr : ∀ s, t < s → zeroGapCentre M (L ∘ D.encode) δ s < 0)
include hL h0 hb hδ ht heq hl hr

/-- A report at index zero on a miss has asymptotically vanishing probability. -/
theorem targetMiss_prob :
    Tendsto (fun n => targetLaw M π n {ζ | ¬ D.targetHit C L δ n ζ}) atTop (𝓝 0) := by
  exact D.transfer_prob C (fun n => (D.measurableSet_targetHit C hL δ n).compl)
    (fun _ _ h => not_congr (h.hit L δ))
    ((D.rule C).menuZeroMiss_prob (D.rule_recordCut_moments C) (hL.comp D.measurable_encode)
      (fun x => h0 (D.encode x)) (fun x => hb (D.encode x)) hδ ht heq hl hr)

/-- The native index uses every survivor and the first strict comparison
after replacement, including the prescribed fallback on a miss. -/
theorem targetIndex_lln (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => targetLaw M π n
      {ζ | ε ≤ |(D.targetIndex C L δ n ζ : ℝ) / population n - t|}) atTop (𝓝 0) := by
  refine D.transfer_prob C (fun n => ?_) (fun n ω h => ?_)
    ((D.rule C).menuZeroIndex_lln (D.rule_recordCut_moments C) (hL.comp D.measurable_encode)
      (fun x => h0 (D.encode x)) (fun x => hb (D.encode x)) hδ ht heq hl hr ε hε)
  · have hm := (measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
      (D.measurable_targetIndex C hL δ n)
    exact measurableSet_le measurable_const
      (continuous_abs.measurable.comp ((hm.div_const (population n)).sub_const t))
  · simp only [Set.mem_ofPred_eq, h.index]

end Crossing

/-- A single crossing specified by the native prior works for every
measurable selector on the given menu. -/
theorem targetIndex_consistency (hz : Measurable z) (hL : Measurable L)
    (h0 : ∀ y, 0 ≤ L y) (hb : ∀ y, |L y| ≤ B) (ha : 0 < a) (ha1 : a ≤ 1)
    (hs : ∀ᵐ y ∂π, 0 < L y ↔ z y < a) (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ gapCentre π z L δ t = 0 ∧
      (∀ s : ℝ, 0 ≤ s → s < t → 0 < gapCentre π z L δ s) ∧
      (∀ s : ℝ, t < s → gapCentre π z L δ s < 0) ∧
      ∀ C : Selector E ι,
        Tendsto (fun n => targetLaw M π n {ζ | ¬ D.targetHit C L δ n ζ}) atTop (𝓝 0) ∧
        ∀ ε : ℝ, 0 < ε → Tendsto (fun n => targetLaw M π n
          {ζ | ε ≤ |(D.targetIndex C L δ n ζ : ℝ) / population n - t|}) atTop (𝓝 0) := by
  obtain ⟨_, t, ht, heq, hl, hr⟩ := D.crossing hz hL h0 hb ha ha1 hs hδ
  simp_rw [← D.gap_eq hz hL]
  exact ⟨t, ht, heq, hl, hr, fun C =>
    ⟨D.targetMiss_prob C hL h0 hb hδ ht heq hl hr, D.targetIndex_lln C hL h0 hb hδ ht heq hl hr⟩⟩

end ParticleReview.Menu.Lift
