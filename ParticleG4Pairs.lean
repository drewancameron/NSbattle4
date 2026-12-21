module
public import ParticleG4Reset
public import ParticleFamilyGram

/-! # G4. Ordered distinct pairs from a deterministic reset -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- The ancestor map factors at every intermediate reset. -/
theorem resetFamily_comp (n : ℕ) (ω : Noise M.toSamplerData n) {a b k : ℕ}
    (hab : a ≤ b) (hbk : b ≤ k) (i : Label n) :
    resetFamily S n ω a b (resetFamily S n ω b k i) = resetFamily S n ω a k i := by
  induction k, hbk using Nat.le_induction generalizing i with
  | base => rw [resetFamily_of_le S n ω (le_refl b)]; rfl
  | succ k hk ih =>
    rw [resetFamily_succ S n ω hk, resetFamily_succ S n ω (hab.trans hk)]
    by_cases h : i = victimLabel S n k ω
    · subst i; simp [ih]
    · simp [h, ih]

def resetGram (n : ℕ) (ω : Noise M.toSamplerData n) (l t : ℝ) (f g : Point d → ℝ) :=
  (∑ a, resetLive S n (completed n l) (completed n t) a ω f *
    resetLive S n (completed n l) (completed n t) a ω g) / population n

/-- Ordered distinct terminal slots with common ancestor, normalised by N−1. -/
def splitPairs (n : ℕ) (ω : Noise M.toSamplerData n) (l t : ℝ) (f g : Point d → ℝ) :=
  let A := resetFamily S n ω (completed n l) (completed n t)
  let X := S.live n ω (completed n t)
  (∑ i, ∑ j, if i ≠ j ∧ A i = A j then f (X i) * g (X j) else 0) / (n+1:ℝ)

theorem splitPairs_self (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) (f g : Point d → ℝ) :
    splitPairs S n ω t t f g = 0 := by
  simp [splitPairs, resetFamily_of_le S n ω (le_refl (completed n t))]

private theorem pair_sum {n : ℕ} (A : Label n → Label n) (F G : Label n → ℝ) :
    (∑ a, (∑ i, (if A i = a then (1:ℝ) else 0) * F i) *
      (∑ j, (if A j = a then (1:ℝ) else 0) * G j)) - (∑ i, F i * G i) =
    ∑ i, ∑ j, if i ≠ j ∧ A i = A j then F i * G j else 0 := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Finset.mul_sum, show F i * G i = ∑ j, if i = j then F i * G j else 0 by simp,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst j; simp
  · simp [h, eq_comm (a := A j)]

theorem splitPairs_eq (n : ℕ) (ω : Noise M.toSamplerData n) (l t : ℝ) (f g : Point d → ℝ) :
    splitPairs S n ω l t f g = population n / (n+1:ℝ) *
      (resetGram S n ω l t f g - S.liveMean n ω (completed n t) (fun x => f x * g x)) := by
  have hp : 0 < population n := by unfold population; positivity
  let X := S.live n ω (completed n t)
  dsimp only [splitPairs, resetGram, resetLive, RefreshSchedule.liveMean]
  rw [← pair_sum (resetFamily S n ω (completed n l) (completed n t))
    (fun i => f (X i)) (fun i => g (X i))]
  unfold X population
  field_simp

theorem splitPairs_zero (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) (f g : Point d → ℝ) :
    splitPairs S n ω 0 t f g = population n / (n+1:ℝ) *
      (markedGram S n ω t f t g - S.liveMean n ω (completed n t) (fun x => f x * g x)) := by
  rw [splitPairs_eq]
  simp only [resetGram, resetLive, show completed n 0 = 0 by simp [completed], resetFamily_zero, markedGram, familyLive]

variable {f g : Point d → ℝ}

theorem measurable_splitPairs (n : ℕ) (l t : ℝ) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun ω => splitPairs S n ω l t f g) := by
  dsimp only [splitPairs]
  refine (Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
    Measurable.ite ?_ ?_ measurable_const).div_const _
  · exact ((measurable_resetFamily S n (completed n l) (completed n t)).mono
      ((completedFiltration M.toSamplerData n).le _) le_rfl)
        (Set.to_countable {A : Label n → Label n | i ≠ j ∧ A i = A j}).measurableSet
  · exact (hf.comp ((measurable_pi_apply i).comp (S.measurable_live n _))).mul
      (hg.comp ((measurable_pi_apply j).comp (S.measurable_live n _)))

/-- A shift making every pair weight nonnegative gives an antitone statistic.
For signed marks choose c as the product of the two envelopes. -/
theorem splitPairs_shift_antitone (n : ℕ) (ω : Noise M.toSamplerData n) (t c : ℝ)
    (h : ∀ x y, 0 ≤ f x * g y + c) :
    AntitoneOn (fun l => splitPairs S n ω l t f g +
      c * splitPairs S n ω l t (fun _ => 1) (fun _ => 1)) (Icc 0 t) := by
  intro a _ b hb hab
  have hmono : Monotone (completed n) := fun _ _ h =>
    Nat.floor_mono (mul_le_mul_of_nonneg_left h (by unfold population; positivity))
  dsimp only [splitPairs]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have himp : i ≠ j ∧ resetFamily S n ω (completed n b) (completed n t) i =
      resetFamily S n ω (completed n b) (completed n t) j →
      i ≠ j ∧ resetFamily S n ω (completed n a) (completed n t) i =
      resetFamily S n ω (completed n a) (completed n t) j := by
    rintro ⟨hne,he⟩
    exact ⟨hne, by rw [← resetFamily_comp S n ω (hmono hab) (hmono hb.2) i,
      ← resetFamily_comp S n ω (hmono hab) (hmono hb.2) j, he]⟩
  split
  · rename_i hh; simp [himp hh]
  · simp only [mul_zero, add_zero]
    split <;> simp [h]

theorem splitPairs_antitone (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    AntitoneOn (fun l => splitPairs S n ω l t f g) (Icc 0 t) := by
  simpa using splitPairs_shift_antitone S n ω t 0
    (f := f) (g := g) (fun x y => by simpa using mul_nonneg (hf x) (hg y))

end ParticleReview
