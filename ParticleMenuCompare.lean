module

public import ParticleMenuPrior
public import ParticleMenuSwitch

/-! # A fitted variance gate and its deterministic comparator

The gate uses the survivor cloud immediately after deletion and before
choosing a parent. At most countably many thresholds can tie the limiting
spread on a set of positive time measure. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Menu.Lift
variable {d : ℕ} {M : Model d} {E : Type*} [MeasurableSpace E]
    {π : Measure E} [IsProbabilityMeasure π] {z L f : E → ℝ}
    {K : Bool → Fin M.T → Kernel E E} (D : Lift M π z K) {B b : ℝ}

/-- The two choice guarantees instantiate the very same variance witness
for the fitted selector and the oracle, for every fixed positive tolerance. -/
structure Comparison (L : E → ℝ) (C : Selector E Bool) (i : ℝ → Bool) : Prop where
  measurable : Measurable i
  stable : GridStable i
  fitted : D.Chooses C i
  reference : D.Chooses (clock E i) i
  stopped : ∀ {δ : ℝ}, 0 < δ → ∃ t, D.Stopped L i δ t

omit [IsProbabilityMeasure π] in
theorem clock_eq (hf : Measurable f) (b : ℝ) :
    D.switchClock f b = fun s => gate b (spreadAt π z f s) :=
  funext fun s => congrArg (gate b) (D.fluidSpread_eq hf s)

variable [MeasurableEq E] {D}

theorem Inference.compare (h : D.Inference L) (hz : Measurable z) (hf : Measurable f)
    (hb : ∀ y, |f y| ≤ B)
    (hne : ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), fluidSpread M (f ∘ D.encode) s ≠ b) :
    D.Comparison L (switch z hz f hf b) (D.switchClock f b) := by
  have hi := D.measurable_switchClock hf hb b
  have hg := D.switchClock_gridStable hf hb hne
  exact ⟨hi,hg,(D.chooses_iff_agrees _ _).mpr (D.switch_agrees hz hf hb hne),
    D.clock_chooses hg,h hi hg⟩

/-- This condition and the deterministic comparator involve only integrals
over the physical target. An isolated crossing may occur at the stop itself. -/
theorem Inference.compare_native (h : D.Inference L) (hz : Measurable z) (hf : Measurable f)
    (hb : ∀ y, |f y| ≤ B)
    (hne : ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), spreadAt π z f s ≠ b) :
    D.Comparison L (switch z hz f hf b) (fun s => gate b (spreadAt π z f s)) := by
  rw [← D.clock_eq hf b]
  apply h.compare hz hf hb
  simpa only [D.fluidSpread_eq hf] using hne

/-- The same exceptional set works for every tolerance and report. -/
theorem Inference.all_switches (h : D.Inference L) (hz : Measurable z) (hf : Measurable f)
    (hb : ∀ y, |f y| ≤ B) :
    ∃ bad : Set ℝ, bad.Countable ∧ ∀ b ∉ bad,
      D.Comparison L (switch z hz f hf b) (fun s => gate b (spreadAt π z f s)) := by
  refine ⟨_,countable_bad_threshold (ν := volume.restrict (Ioi (0:ℝ)))
    (D.continuous_spreadAt hf hb).measurable,?_⟩
  intro b hgood
  exact h.compare_native hz hf hb (not_not.mp hgood)

end ParticleReview.Menu.Lift
