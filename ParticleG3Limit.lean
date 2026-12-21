module

public import ParticleG3Matrix
public import ParticleG3Pair
public import ParticleG3CutSlot
public import ParticleG3TotalSlot

/-! # G3. The joint fixed-time law for scores computed on the actual row -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
    {H t C D : ℝ} {f g : Point d → ℝ}

theorem g3Slot_score (hrev : S.Reversible) (ht : 0 ≤ t) (i : G3Kind)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ C) :
    ∃ P, G3Slot S t (g3Response S i f t) P (g3Score S i f) := by
  cases i with
  | cut => exact g3Slot_cut S hrev ht hf bf
  | total => exact g3Slot_total S hrev ht hf bf

/-- The mixed, cut and total blocks share one seed forest and one covariance law. -/
theorem g3PairLLN (hrev : S.Reversible) (hH : 0 ≤ H) (i j : G3Kind)
    (hf : Measurable f) (hg : Measurable g) (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D) :
    G3PairLLN H (g3Score S i f) (g3Score S j g) (g3Target S i f j g) := by
  intro t u ht hu
  obtain ⟨_,h⟩ := g3Slot_score S hrev ht.1 i hf bf
  obtain ⟨_,k⟩ := g3Slot_score S hrev hu.1 j hg bg
  obtain ⟨_,hy⟩ := g3Observed_score S hH j hg bg
  exact g3Gram_fixed S hrev ht.2 hu.2 h k hy

theorem g3Target_cut_cut (t u : ℝ) (f g : Point d → ℝ) :
    g3Target S .cut f .cut g t u = cutCovariance S t f u g := rfl

end ParticleReview
