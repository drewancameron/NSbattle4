module

public import ParticleModerateHitUncapped
public import ParticleModerateHitRate

/-! # Moderate deviations of the strict death count

The count is the number of completed replacements when the current maximum
rank is first strictly below the given level. Its fluctuation uses the
literal centering by N b and division by √N. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real NestedSampling
namespace ParticleReview.Moderate
variable {d : ℕ} (M : Model d) {b H V : ℝ} {h : ℕ → ℝ}

open Classical in
/-- Search the original row, starting at event zero. Return zero on a miss. -/
def firstStrictCount (b : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) : ℕ :=
  if hs : ∃ j, currentMass M n ω j < r b then Nat.find hs else 0

theorem firstStrictCount_spec (n : ℕ) (ω : Noise M.toSamplerData n)
    (hs : ∃ j, currentMass M n ω j < r b) :
    currentMass M n ω (firstStrictCount M b n ω) < r b ∧
      ∀ k < firstStrictCount M b n ω, r b ≤ currentMass M n ω k := by
  classical
  rw [firstStrictCount,dite_eq_left hs]
  exact ⟨Nat.find_spec hs,fun k hk => not_lt.mp (Nat.find_min hs hk)⟩

theorem firstStrictCount_miss (n : ℕ) (ω : Noise M.toSamplerData n)
    (hm : ∀ j, r b ≤ currentMass M n ω j) : firstStrictCount M b n ω = 0 := by
  rw [firstStrictCount,dite_eq_right (fun ⟨j,hj⟩ => hj.not_ge (hm j))]

theorem firstStrictCount_time (b : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    firstStrictTime M b n ω = (firstStrictCount M b n ω : ℝ) / population n := by
  by_cases hs : ∃ j, currentMass M n ω j < r b
  · obtain ⟨hj,hmin⟩ := firstStrictCount_spec M n ω hs
    exact firstStrictTime_first M n ω _ hj hmin
  push Not at hs
  rw [firstStrictTime_miss M n ω hs,firstStrictCount_miss M n ω hs,Nat.cast_zero,zero_div]

theorem measurable_firstStrictCount (b : ℝ) (n : ℕ) : Measurable (firstStrictCount M b n) := by
  have he : firstStrictCount M b n = fun ω => completed n (firstStrictTime M b n ω) := by
    funext ω
    rw [firstStrictCount_time,completed_grid]
  rw [he]
  exact ((measurable_firstStrictTime M b n).const_mul _).nat_floor

theorem count_normalization (n j : ℕ) (b : ℝ) :
    ((j : ℝ) - population n * b) / sqrt (population n) =
      sqrt (population n) * ((j : ℝ) / population n - b) := by
  have hN : 0 < population n := by unfold population; positivity
  have hR := Real.sqrt_pos.mpr hN
  rw [div_eq_iff hR.ne',mul_right_comm,← sq,Real.sq_sqrt hN.le,mul_sub,
    mul_div_cancel₀ _ hN.ne']

theorem firstStrictCount_equivalent (hh : Scale h) (hb : 0 ≤ b) :
    Equivalent (runLaw M.toSamplerData) h
      (fun n ω => ((firstStrictCount M b n ω : ℝ) - population n * b) / sqrt (population n))
      (fun n ω => -centeredRecord M n ω b (cutTest M (r b) (fun _ => 1))) := by
  simpa only [count_normalization,firstStrictCount_time] using firstStrictTime_equivalent M hh hb

theorem firstStrictCount_mdp_of_record (hh : Scale h) (hb : 0 ≤ b)
    (hx : MDP (runLaw M.toSamplerData) h
      (fun n ω => centeredRecord M n ω b (cutTest M (r b) (fun _ => 1))) V) :
    MDP (runLaw M.toSamplerData) h
      (fun n ω => ((firstStrictCount M b n ω : ℝ) - population n * b) / sqrt (population n)) V :=
  hx.neg.congr hh (firstStrictCount_equivalent M hh hb)

theorem cappedCount_mdp_of_record (hh : Scale h) (hb : 0 ≤ b) (hH : b < H)
    (hx : MDP (runLaw M.toSamplerData) h
      (fun n ω => centeredRecord M n ω b (cutTest M (r b) (fun _ => 1))) V) :
    MDP (runLaw M.toSamplerData) h
      (fun n ω => ((hit (.gaussian M) H b n ω : ℝ) - population n * b) / sqrt (population n)) V := by
  simpa only [count_normalization,hitTime] using hx.neg.congr hh (hit_equivalent M hh hb hH)

end ParticleReview.Moderate
