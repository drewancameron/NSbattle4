module

public import ParticleLateCriticalRegion
public import RefreshGaussianRows

/-! # Exact strict live fractions from completed rank totals

The identity holds at every completed event, including initialization.
A tie at the test rank leaves at least one label outside the strict cut.
No law of the sampler or exceptional set is needed. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d}

/-- The completed quadrature total for the strict rank cut at a/N,
on the population scale. -/
def meshTotal (M : Model d) (a : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :=
  population n * gridTotal (.gaussian M) (rankMark M (a / population n)) n ω k

theorem rankTotal_bridge (S : RefreshSchedule M) (a : ℝ) (n : ℕ)
    (ω : Noise M.toSamplerData n) (k : ℕ) :
    (S.currentMass n ω k < a ↔ remainingWeight n k ≤ gridTotal S (rankMark M a) n ω k) ∧
    S.liveMean n ω k (rankMark M a) =
      min 1 (gridTotal S (rankMark M a) n ω k / remainingWeight n k) := by
  have hv : 0 < remainingWeight n k := Real.exp_pos _
  have hn : 0 < population n := by unfold population; positivity
  rcases lt_or_ge (S.currentMass n ω k) a with h|h
  · have ht := rankMark_after S h le_rfl
    have hl (j) : rankMark M a (S.live n ω k j) = 1 :=
      ite_eq_left ((S.mass_live_le_currentMass n ω k j).trans_lt h)
    refine ⟨iff_of_true h ht,?_⟩
    rw [min_eq_left ((one_le_div hv).mpr ht)]
    simp [RefreshSchedule.liveMean,hl,Label,show (n:ℝ)+2 ≠ 0 by positivity]
  obtain ⟨ht,hr⟩ := Small.before_cut h
    (g := rankMark M a) (fun _ hx => ite_eq_right hx.not_gt)
  have hl : S.liveMean n ω k (rankMark M a) < 1 := by
    have hu := S.one_le_recordAt_strictCut_iff n ω
      (show 0 ≤ (k : ℝ) / population n by positivity) a
    simp only [RefreshSchedule.recordAt,completed_grid,mul_div_cancel₀ _ hn.ne',
      sub_self,ite_true,← show rankMark M a = cutTest M a (fun _ => 1) from rfl,hr] at hu
    exact lt_of_not_ge fun he => h.not_gt (hu.mp he)
  rw [ht,mul_div_cancel_left₀ _ hv.ne',min_eq_right hl.le]
  exact ⟨iff_of_false h.not_gt (mul_lt_of_lt_one_right hv hl).not_ge,rfl⟩

/-- Both identities use the original live labels after event k. -/
theorem meshTotal_bridge (M : Model d) (a : ℝ) (n : ℕ)
    (ω : Noise M.toSamplerData n) (k : ℕ) :
    (currentMass M n ω k < a / population n ↔
      population n * remainingWeight n k ≤ meshTotal M a n ω k) ∧
    liveMean M.toSamplerData n ω k (rankMark M (a / population n)) =
      min 1 (meshTotal M a n ω k / (population n * remainingWeight n k)) := by
  have hn : 0 < population n := by unfold population; positivity
  rw [meshTotal,← RefreshSchedule.gaussian_currentMass,
    ← RefreshSchedule.gaussian_liveMean,mul_le_mul_iff_right₀ hn,
    mul_div_mul_left _ _ hn.ne']
  exact rankTotal_bridge _ _ _ _ _

end ParticleReview.Shrinking
