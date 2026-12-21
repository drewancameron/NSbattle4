module

public import ParticleG3TotalTerminal
public import ParticleG3Drift

/-! # G3. The completed marked total as a centred response -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
  {g : Point d → ℝ} {C t : ℝ}

/-- The exact score from the seed log supplies either slot of the covariance
recursion. Its deterministic response is the one from the completed-total CLT. -/
theorem g3Slot_total (hrev : S.Reversible) (ht : 0 ≤ t)
    (hg : Measurable g) (bg : ∀ x, |g x| ≤ C) :
    ∃ D, G3Slot S t (totalCurve S t g) D (fun n k a ω => totalScore S n k a ω g) :=
  ⟨totalDecrement S t g, ht, totalCurve_regular S ⟨ht,le_rfl⟩ hg bg,
    measurable_totalDecrement S ht hg, totalDecrement_bound S ht hg bg,
    totalDecrement_linear S hrev ht hg bg,
    fun _ hH W B hB _ bW => total_terminal_small S hrev ht hg bg hH W B hB bW⟩

end ParticleReview
