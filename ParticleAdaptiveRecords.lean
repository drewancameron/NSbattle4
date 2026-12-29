module

public import ParticleAdaptiveBirth
public import RefreshRecords

/-! # Records, cutoffs and mass balance for adaptive physical rows -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (S : AdaptiveRule M)

def liveMean (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) (f : Point d → ℝ) : ℝ :=
  (∑ i, f (S.live n ω k i)) / (n+2 : ℝ)

def recordMean (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) (f : Point d → ℝ) : ℝ :=
  S.liveMean n ω 0 f + (∑ i ∈ Finset.range k, f (S.birth n ω (i+1))) / population n

def recordAt (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) (f : Point d → ℝ) : ℝ :=
  let k := completed n t
  let θ := population n * t - k
  if θ = 0 then S.recordMean n ω k f
  else S.recordMean n ω k f + θ * f (S.birth n ω (k+1)) / population n

def currentMass (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => M.mass (S.live n ω k i))

def revealedMass (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) : ℝ :=
  if k = 0 then 1 else M.mass (S.deleted n ω k)

def PositiveCutoffs : Prop :=
  ∀ n, ∀ᵐ ω ∂runLaw M.toSamplerData n, ∀ k,
    0 < S.currentMass n ω k ∧ 0 < S.revealedMass n ω k

/-- G3.7. One deterministic envelope for all strict products chosen through
the last contributing birth. The envelope need not itself be a Markov kernel.
The same growth constant controls its prior integral and its supremum. -/
structure Envelope (H : ℝ) where
  L : ℝ
  one_le : 1 ≤ L
  op : (Point d → ℝ) → Point d → ℝ
  properties : ∀ {f : Point d → ℝ} {B : ℝ}, Measurable f → 0 ≤ f → (∀ x, |f x| ≤ B) →
    Measurable (op f) ∧ 0 ≤ op f ∧ (∀ x, |op f x| ≤ L * B) ∧
      (∫ x, op f x ∂M.prior) ≤ L * ∫ x, f x ∂M.prior
  dominates : ∀ {n k : ℕ}, k ≤ completed n H → ∀ (X : Label n → Point d) (o : OrderCode n)
    (q : ℝ) {f : Point d → ℝ} {B : ℝ}, Measurable f → 0 ≤ f → (∀ x, |f x| ≤ B) →
      refreshProduct M (S.select n k X o).moves q f ≤ op f

variable {S} in
def Envelope.constant {H : ℝ} (E : S.Envelope H) := Real.exp (2 * E.L * (2 * H + 1))

variable {S} in
theorem Envelope.pos {H : ℝ} (E : S.Envelope H) : 0 < E.L := zero_lt_one.trans_le E.one_le

/-- If event k+1 contributes to the interpolated record on [0,H], the
pre-birth index k lies in the range of the envelope. -/
theorem preBirth_le_completed {H : ℝ} {n k : ℕ} (hk : k + 1 ≤ ⌈population n * H⌉₊) :
    k ≤ completed n H :=
  Nat.le_of_succ_le_succ (hk.trans (Nat.ceil_le_floor_add_one _))

theorem mass_birth_le_deleted (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    M.mass (S.birth n ω (k+1)) ≤ M.mass (S.deleted n ω (k+1)) := by
  let X := S.live n ω k
  let i := victim M.toSamplerData X (ω.2 k).1
  let j := i.succAbove (ω.2 k).2.1
  let R := S.select n k X (ω.2 k).1
  change M.mass (R.walk (M.mass (X i)) (X j) (ω.2 k).2.2) ≤ M.mass (X i)
  rcases R.walk_eq_or_lt (M.mass (X i)) (X j) (ω.2 k).2.2 with h|h
  · rw [h]
    exact RefreshSchedule.mass_le_victim (M := M) X _ j
  · exact h.le

theorem mass_live_le_currentMass (n : ℕ) (ω : Noise M.toSamplerData n)
    (k : ℕ) (i : Label n) :
    M.mass (S.live n ω k i) ≤ S.currentMass n ω k :=
  Finset.le_sup' (fun j => M.mass (S.live n ω k j)) (Finset.mem_univ i)

theorem mass_deleted_succ (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    M.mass (S.deleted n ω (k+1)) = S.currentMass n ω k :=
  le_antisymm (S.mass_live_le_currentMass n ω k _)
    (Finset.sup'_le _ _ fun i _ => RefreshSchedule.mass_le_victim (M := M) _ (ω.2 k).1 i)

theorem revealedMass_succ (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    S.revealedMass n ω (k+1) = S.currentMass n ω k := by
  simp [revealedMass, S.mass_deleted_succ]

theorem antitone_currentMass (n : ℕ) (ω : Noise M.toSamplerData n) :
    Antitone (S.currentMass n ω) := by
  apply antitone_nat_of_succ_le
  intro k
  apply Finset.sup'_le
  intro i _
  simp only [live, Function.update_apply]
  split
  · exact (S.mass_birth_le_deleted n ω k).trans_eq (S.mass_deleted_succ n ω k)
  · exact S.mass_live_le_currentMass n ω k i

/-- Only the victim label changes at event k+1. Each survivor contributes once on both sides. -/
theorem liveSum_succ_sub (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ)
    (f : Point d → ℝ) :
    (∑ j, f (S.live n ω (k+1) j)) - (∑ j, f (S.live n ω k j)) =
      f (S.birth n ω (k+1)) - f (S.deleted n ω (k+1)) := by
  classical
  let X := S.live n ω k
  let i := victim M.toSamplerData X (ω.2 k).1
  let b := S.eventBirth k X (ω.2 k)
  change (∑ j, (f ∘ Function.update X i b) j) - (∑ j, (f ∘ X) j) = f b - f (X i)
  rw [Function.comp_update, Finset.sum_update_of_mem (Finset.mem_univ i),
    Finset.sdiff_singleton_eq_erase]
  rw [← Finset.sum_erase_add Finset.univ (f ∘ X) (Finset.mem_univ i)]
  simp only [Function.comp_apply]
  ring

/-- The change in the empirical live mean is the birth minus deletion, divided by N. -/
theorem population_mul_liveMean_succ_sub (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ)
    (f : Point d → ℝ) :
    population n * (S.liveMean n ω (k+1) f - S.liveMean n ω k f) =
      f (S.birth n ω (k+1)) - f (S.deleted n ω (k+1)) := by
  rw [liveMean, liveMean, ← sub_div, population, mul_div_cancel₀ _ (by positivity)]
  exact S.liveSum_succ_sub n ω k f

/-- Initial particles and all births through event k consist of the live and deleted records,
with each occurrence counted at its own label or event. -/
theorem liveSum_add_deletedSum (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ)
    (f : Point d → ℝ) :
    (∑ i, f (S.live n ω k i)) + ∑ j ∈ Finset.range k, f (S.deleted n ω (j+1)) =
      (∑ i, f (ω.1 i)) + ∑ j ∈ Finset.range k, f (S.birth n ω (j+1)) := by
  induction k with
  | zero => simp [live]
  | succ k ih =>
    simp only [Finset.sum_range_succ]
    linarith [S.liveSum_succ_sub n ω k f]

/-- The historical record functional splits exactly into the current live mean and the
sum over completed deletions, each carrying weight 1/N. -/
theorem recordMean_eq_liveMean_add_deleted (n : ℕ) (ω : Noise M.toSamplerData n)
    (k : ℕ) (f : Point d → ℝ) :
    S.recordMean n ω k f = S.liveMean n ω k f +
      (∑ j ∈ Finset.range k, f (S.deleted n ω (j+1))) / population n := by
  unfold recordMean liveMean population
  rw [← add_div, ← add_div]
  exact congrArg (· / (n + 2 : ℝ)) (S.liveSum_add_deletedSum n ω k f).symm

/-- Historical and live tests agree on the strict sublevel of the current cutoff,
including every occurrence of a repeated site. -/
theorem recordMean_cutTest_currentMass (n : ℕ) (ω : Noise M.toSamplerData n)
    (k : ℕ) (f : Point d → ℝ) :
    S.recordMean n ω k (cutTest M (S.currentMass n ω k) f) =
      S.liveMean n ω k (cutTest M (S.currentMass n ω k) f) := by
  rw [recordMean_eq_liveMean_add_deleted]
  have hz : ∀ j ∈ Finset.range k, cutTest M (S.currentMass n ω k) f
      (S.deleted n ω (j+1)) = 0 :=
    fun j hj => ite_eq_right ((S.antitone_currentMass n ω (Finset.mem_range.mp hj).le).trans_eq (S.mass_deleted_succ n ω j).symm).not_gt
  rw [Finset.sum_eq_zero hz, zero_div, add_zero]

/-- The live mean is the strict historical trim plus the actual contribution of live
labels tied at the cutoff. No distributional assumption on the boundary labels is needed. -/
theorem liveMean_eq_recordMean_cut_add_boundary (n : ℕ)
    (ω : Noise M.toSamplerData n) (k : ℕ) (f : Point d → ℝ) :
    S.liveMean n ω k f =
      S.recordMean n ω k (cutTest M (S.currentMass n ω k) f) +
      S.liveMean n ω k (fun x => if M.mass x = S.currentMass n ω k then f x else 0) := by
  rw [recordMean_cutTest_currentMass]
  unfold liveMean
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rcases (S.mass_live_le_currentMass n ω k i).lt_or_eq with h | h
  · simp [cutTest, h, h.ne]
  · simp [cutTest, h]

theorem recordMean_succ (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) (f : Point d → ℝ) :
    S.recordMean n ω (k+1) f =
      S.recordMean n ω k f + f (S.birth n ω (k+1)) / population n := by
  simp only [recordMean, Finset.sum_range_succ, add_div, add_assoc]

theorem recordMean_nonneg (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ)
    {f : Point d → ℝ} (hn : 0 ≤ f) : 0 ≤ S.recordMean n ω k f :=
  add_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => hn _) (by positivity))
    (div_nonneg (Finset.sum_nonneg fun _ _ => hn _) (by unfold population; positivity))

theorem monotone_recordMean (n : ℕ) (ω : Noise M.toSamplerData n)
    {f : Point d → ℝ} (hf : 0 ≤ f) : Monotone (fun k => S.recordMean n ω k f) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [S.recordMean_succ]
  exact le_add_of_nonneg_right (div_nonneg (hf _) (by unfold population; positivity))

theorem measurable_recordMean (n k : ℕ) {w : Point d → ℝ} (hw : Measurable w) :
    Measurable (fun ω => S.recordMean n ω k w) := by
  simp only [recordMean,liveMean,live]
  exact ((Finset.measurable_fun_sum _ fun j _ =>
    hw.comp ((measurable_pi_apply j).comp measurable_fst)).div_const _).add
      ((Finset.measurable_fun_sum _ fun j _ => hw.comp (S.measurable_birth n _)).div_const _)

end ParticleReview.AdaptiveRule
