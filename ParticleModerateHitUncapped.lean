module

public import ParticleModerateHit
public import ParticleUncapped
import CutoffFluctuationMoment

/-! # Uncapped strict clearance at moderate speeds

The comparison includes streams on which strict clearance never occurs.
Their outer probability is negligible, so any real-valued choice there
has the same exponential equivalence. The concrete time uses the existing
uncapped report with zero on a miss. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real NestedSampling
namespace ParticleReview.Moderate
variable {d : ℕ} (M : Model d) {b H : ℝ} {h : ℕ → ℝ}

private theorem hit_before_cap (n : ℕ) (ω : Noise M.toSamplerData n)
    (he : hit (.gaussian M) H b n ω ≠ completed n H) :
    let j := hit (.gaussian M) H b n ω
    currentMass M n ω j < r b ∧ ∀ k < j, r b ≤ currentMass M n ω k := by
  intro j
  have hj : j < completed n H := lt_of_le_of_ne (hit_le _ _ _ _ _) he
  constructor
  · rw [← RefreshSchedule.gaussian_currentMass]
    exact lt_of_not_ge fun hq =>
      (lt_irrefl j) ((lt_hit_iff (.gaussian M) H b n ω j).mpr ⟨hj,hq⟩)
  · intro k hk
    rw [← RefreshSchedule.gaussian_currentMass]
    exact ((lt_hit_iff (.gaussian M) H b n ω k).mp hk).2

theorem hit_nonclearance_negligible (hh : Scale h) (hb : 0 ≤ b) :
    Negligible (runLaw M.toSamplerData) h
      (fun n => {ω | ¬∃ j, currentMass M n ω j < r b}) := by
  apply (hit_cap_negligible M hh hb (lt_add_one b)).mono
  filter_upwards with n ω hm
  exact by_contra fun he => hm ⟨_, (hit_before_cap M n ω he).1⟩

/-- The rule on successful streams is the only assumption on the reported time. -/
theorem hit_uncapped_equivalent (hh : Scale h) (hb : 0 ≤ b)
    (T : ∀ n, Noise M.toSamplerData n → ℝ)
    (hT : ∀ n ω j, currentMass M n ω j < r b → (∀ k < j, r b ≤ currentMass M n ω k) →
      T n ω = (j : ℝ) / population n) :
    Equivalent (runLaw M.toSamplerData) h
      (fun n ω => sqrt (population n) * (T n ω - b))
      (fun n ω => -centeredRecord M n ω b (cutTest M (r b) (fun _ => 1))) := by
  refine Equivalent.trans ?_ hh (hit_equivalent M hh hb (lt_add_one b))
  intro ε hε
  apply (hit_cap_negligible M hh hb (lt_add_one b)).mono
  filter_upwards [hh.pos] with n hn ω hω
  by_contra he
  obtain ⟨hj,hk⟩ := hit_before_cap M n ω he
  simp only [mem_ofPred_eq, hT n ω _ hj hk, hitTime, sub_self, abs_zero] at hω
  exact (mul_pos hε hn).not_ge hω

/-- Physical time of the first strict hit, starting at event zero and returning
zero if the stream never clears the cut. -/
def firstStrictTime (b : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  firstStrictValue n b (currentMass M n ω) (fun _ => 0) 0

theorem measurable_firstStrictTime (b : ℝ) (n : ℕ) : Measurable (firstStrictTime M b n) :=
  measurable_firstStrictValue n b (measurable_currentMass M n)
    (fun _ => measurable_const) 0

theorem firstStrictTime_first (n : ℕ) (ω : Noise M.toSamplerData n) (j : ℕ)
    (hj : currentMass M n ω j < r b) (hmin : ∀ k < j, r b ≤ currentMass M n ω k) :
    firstStrictTime M b n ω = (j : ℝ) / population n := by
  obtain ⟨i,hi,hi',he⟩ := firstStrictValue_first n b (currentMass M n ω) (fun _ => 0) 0 ⟨j,hj⟩
  have hij : i = j := le_antisymm (le_of_not_gt fun h => hj.not_ge (hi' _ h))
    (le_of_not_gt fun h => hi.not_ge (hmin _ h))
  rw [firstStrictTime,he,hij]
  rfl

theorem firstStrictTime_miss (n : ℕ) (ω : Noise M.toSamplerData n)
    (hm : ∀ j, r b ≤ currentMass M n ω j) : firstStrictTime M b n ω = 0 :=
  firstStrictValue_of_miss n b _ _ _ hm

theorem firstStrictTime_equivalent (hh : Scale h) (hb : 0 ≤ b) :
    Equivalent (runLaw M.toSamplerData) h
      (fun n ω => sqrt (population n) * (firstStrictTime M b n ω - b))
      (fun n ω => -centeredRecord M n ω b (cutTest M (r b) (fun _ => 1))) :=
  hit_uncapped_equivalent M hh hb _ (firstStrictTime_first M)

end ParticleReview.Moderate
