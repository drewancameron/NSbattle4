module

public import Challenge
public import ParticleSupportConditional

/-! # Structural zeros under copying: the miss of the unmodified rule

This file records the obstruction for the original copying mechanism with
no pilot and no restart. The statement is pathwise and abstract. A history
on any state space consists of live clouds `X k` of `n + 2` labels after `k`
replacements and deleted states `dead j` for events `j ≥ 1`. Assume

* every state at index `k + 1` is a copy of some state at index `k`,
* the state deleted at event `k + 1` is taken from the cloud at index `k`,
* every initial score is zero.

Then at every index the dead sum with the exact `eventWeight` vanishes, the
live remainder vanishes, and the strict post-replacement inequality
`liveRemainder < δ * deadSum` fails for every real `δ`.

For an independent initial cloud of `n + 2` draws from `π` the zero-only
initial cloud has probability `(π {L = 0}) ^ (n + 2)`, which is positive
when the score law has an atom at zero. Hence the strict hit is not almost
sure for any run whose initial cloud is almost everywhere measurable with
that product law and whose births are copies on every stream.

No claim is made for rules that can move a particle to a state outside the
current cloud. The definitions below agree definitionally with `deadSum`,
`liveRemainder` and `stopExists` in `Challenge`. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.RandomRank

variable {E : Type*}

/-! ## Pathwise quantities on an arbitrary state space -/

/-- The dead sum of a recorded deletion sequence with the exact event
weights. Event indices start at one. -/
def copyDeadSum (L : E → ℝ) (n : ℕ) (dead : ℕ → E) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, eventWeight n (i+1) * L (dead (i+1))

/-- The live remainder after `k` replacements. -/
def copyLiveRemainder (L : E → ℝ) (n : ℕ) (X : ℕ → Label n → E) (k : ℕ) : ℝ :=
  remainingWeight n k * ((∑ i, L (X k i)) / (n+2 : ℝ))

/-- The completed total after `k` replacements. -/
def copyTotal (L : E → ℝ) (n : ℕ) (X : ℕ → Label n → E) (dead : ℕ → E) (k : ℕ) : ℝ :=
  copyDeadSum L n dead k + copyLiveRemainder L n X k

/-- A strict post-replacement hit at some event index `k ≥ 1`. -/
def copyStopExists (L : E → ℝ) (n : ℕ) (X : ℕ → Label n → E) (dead : ℕ → E)
    (δ : ℝ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ copyLiveRemainder L n X k < δ * copyDeadSum L n dead k

section Challenge
variable {d : ℕ}

/-- The abstract dead sum is the dead sum of the original sampler. -/
theorem deadSum_eq_copyDeadSum (M : SamplerData d) (n : ℕ) (ω : Noise M n) (k : ℕ) :
    deadSum M n ω k = copyDeadSum M.likelihood n (deleted M n ω) k := rfl

/-- The abstract live remainder is the live remainder of the original sampler. -/
theorem liveRemainder_eq_copyLiveRemainder (M : SamplerData d) (n : ℕ) (ω : Noise M n)
    (k : ℕ) :
    liveRemainder M n ω k = copyLiveRemainder M.likelihood n (live M n ω) k := rfl

/-- The abstract total is the total of the original sampler. -/
theorem total_eq_copyTotal (M : SamplerData d) (n : ℕ) (ω : Noise M n) (k : ℕ) :
    total M n ω k = copyTotal M.likelihood n (live M n ω) (deleted M n ω) k := rfl

/-- The abstract strict hit is the strict hit of the original sampler. -/
theorem stopExists_iff_copyStopExists (M : SamplerData d) (n : ℕ) (ω : Noise M n)
    (δ : ℝ) :
    stopExists M n ω δ ↔
      copyStopExists M.likelihood n (live M n ω) (deleted M n ω) δ := Iff.rfl

end Challenge

/-! ## The pathwise obstruction -/

section Pathwise
variable {L : E → ℝ} {n : ℕ} {X : ℕ → Label n → E} {dead : ℕ → E}

/-- Copying preserves a zero-only cloud at every index. -/
theorem copy_live_score_zero (hcopy : ∀ k i, ∃ j, X (k+1) i = X k j)
    (h0 : ∀ i, L (X 0 i) = 0) : ∀ k i, L (X k i) = 0 := by
  intro k
  induction k with
  | zero => exact h0
  | succ k ih =>
    intro i
    obtain ⟨j, hj⟩ := hcopy k i
    rw [hj]
    exact ih j

/-- Every deleted state of a zero-only copying history has score zero. -/
theorem copy_dead_score_zero (hcopy : ∀ k i, ∃ j, X (k+1) i = X k j)
    (hdead : ∀ k, ∃ i, dead (k+1) = X k i) (h0 : ∀ i, L (X 0 i) = 0) (k : ℕ) :
    L (dead (k+1)) = 0 := by
  obtain ⟨i, hi⟩ := hdead k
  rw [hi]
  exact copy_live_score_zero hcopy h0 k i

/-- The dead sum with the exact event weights vanishes at every index. -/
theorem copyDeadSum_eq_zero (hcopy : ∀ k i, ∃ j, X (k+1) i = X k j)
    (hdead : ∀ k, ∃ i, dead (k+1) = X k i) (h0 : ∀ i, L (X 0 i) = 0) (k : ℕ) :
    copyDeadSum L n dead k = 0 := by
  unfold copyDeadSum
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [copy_dead_score_zero hcopy hdead h0 i, mul_zero]

/-- The live remainder vanishes at every index. -/
theorem copyLiveRemainder_eq_zero (hcopy : ∀ k i, ∃ j, X (k+1) i = X k j)
    (h0 : ∀ i, L (X 0 i) = 0) (k : ℕ) : copyLiveRemainder L n X k = 0 := by
  unfold copyLiveRemainder
  rw [Finset.sum_eq_zero fun i _ => copy_live_score_zero hcopy h0 k i, zero_div, mul_zero]

/-- The completed total vanishes at every index. -/
theorem copyTotal_eq_zero (hcopy : ∀ k i, ∃ j, X (k+1) i = X k j)
    (hdead : ∀ k, ∃ i, dead (k+1) = X k i) (h0 : ∀ i, L (X 0 i) = 0) (k : ℕ) :
    copyTotal L n X dead k = 0 := by
  rw [copyTotal, copyDeadSum_eq_zero hcopy hdead h0, copyLiveRemainder_eq_zero hcopy h0,
    add_zero]

/-- No strict post-replacement hit occurs, for any real tolerance. -/
theorem copy_not_stopExists (hcopy : ∀ k i, ∃ j, X (k+1) i = X k j)
    (hdead : ∀ k, ∃ i, dead (k+1) = X k i) (h0 : ∀ i, L (X 0 i) = 0) (δ : ℝ) :
    ¬ copyStopExists L n X dead δ := by
  rintro ⟨k, -, hk⟩
  rw [copyLiveRemainder_eq_zero hcopy h0, copyDeadSum_eq_zero hcopy hdead h0, mul_zero] at hk
  exact lt_irrefl _ hk

/-- **Structural-zero obstruction for copying.** If every state at index
`k + 1` is copied from a state at index `k`, every deleted state is taken
from the current cloud and all initial scores are zero, then at every index
the dead sum with the exact event weights and the live remainder are zero,
and no strict post-replacement hit occurs for any real tolerance. -/
theorem zeroCopy_obstruction (hcopy : ∀ k i, ∃ j, X (k+1) i = X k j)
    (hdead : ∀ k, ∃ i, dead (k+1) = X k i) (h0 : ∀ i, L (X 0 i) = 0) :
    (∀ k, copyDeadSum L n dead k = 0 ∧ copyLiveRemainder L n X k = 0) ∧
      ∀ δ : ℝ, ¬ copyStopExists L n X dead δ :=
  ⟨fun k => ⟨copyDeadSum_eq_zero hcopy hdead h0 k, copyLiveRemainder_eq_zero hcopy h0 k⟩,
    copy_not_stopExists hcopy hdead h0⟩

end Pathwise

/-! ## The explicit copying recursion

At each event one label is deleted and overwritten by the state of a parent
label of the current cloud. The victim and parent sequences are arbitrary,
so they may depend on the stream through any tie-breaking and seed rule. -/

section Recursion
variable {n : ℕ}

/-- The cloud after `k` deletions under pure copying. -/
def copyLive (x : Label n → E) (victim parent : ℕ → Label n) : ℕ → Label n → E
  | 0 => x
  | k+1 =>
    Function.update (copyLive x victim parent k) (victim k)
      (copyLive x victim parent k (parent k))

/-- The state deleted at event `j ≥ 1` under pure copying. -/
def copyDeleted (x : Label n → E) (victim parent : ℕ → Label n) (j : ℕ) : E :=
  copyLive x victim parent (j-1) (victim (j-1))

theorem copyLive_copied (x : Label n → E) (victim parent : ℕ → Label n) (k : ℕ)
    (i : Label n) :
    ∃ j, copyLive x victim parent (k+1) i = copyLive x victim parent k j := by
  by_cases hi : i = victim k
  · exact ⟨parent k, by rw [copyLive, hi, Function.update_self]⟩
  · exact ⟨i, by rw [copyLive, Function.update_of_ne hi]⟩

theorem copyDeleted_mem (x : Label n → E) (victim parent : ℕ → Label n) (k : ℕ) :
    ∃ i, copyDeleted x victim parent (k+1) = copyLive x victim parent k i :=
  ⟨victim k, rfl⟩

/-- The obstruction for the explicit copying recursion from a zero-only
initial cloud, with arbitrary victim and parent sequences. -/
theorem copyLive_obstruction {L : E → ℝ} (x : Label n → E) (victim parent : ℕ → Label n)
    (h0 : ∀ i, L (x i) = 0) :
    (∀ k, copyDeadSum L n (copyDeleted x victim parent) k = 0 ∧
        copyLiveRemainder L n (copyLive x victim parent) k = 0) ∧
      ∀ δ : ℝ, ¬ copyStopExists L n (copyLive x victim parent)
        (copyDeleted x victim parent) δ :=
  zeroCopy_obstruction (copyLive_copied x victim parent) (copyDeleted_mem x victim parent) h0

end Recursion

/-! ## Streams of the original sampler on which every birth is a copy -/

section Sampler
variable {d : ℕ}

/-- On a stream of the original sampler where every state at index `k + 1`
is a copy of a state at index `k` and the initial cloud has zero likelihood,
the dead sum, live remainder and total vanish at every index and the run
never stops. The copying hypothesis is an assumption on the stream. -/
theorem sampler_zeroCopy (M : SamplerData d) (n : ℕ) (ω : Noise M n)
    (hcopy : ∀ k i, ∃ j, live M n ω (k+1) i = live M n ω k j)
    (h0 : ∀ i, M.likelihood (ω.1 i) = 0) :
    (∀ k, deadSum M n ω k = 0 ∧ liveRemainder M n ω k = 0 ∧ total M n ω k = 0) ∧
      ∀ δ : ℝ, ¬ stopExists M n ω δ ∧ stopTime M n ω δ = none ∧
        reportedEvidence M n ω δ = none := by
  have hdead : ∀ k, ∃ i, deleted M n ω (k+1) = live M n ω k i :=
    fun k => ⟨victim M (live M n ω k) (ω.2 k).1, rfl⟩
  have h0' : ∀ i, M.likelihood (live M n ω 0 i) = 0 := h0
  refine ⟨fun k => ⟨copyDeadSum_eq_zero hcopy hdead h0' k,
    copyLiveRemainder_eq_zero hcopy h0' k, copyTotal_eq_zero hcopy hdead h0' k⟩, fun δ => ?_⟩
  have hn : ¬ stopExists M n ω δ := copy_not_stopExists hcopy hdead h0' δ
  have ht : stopTime M n ω δ = none := by
    classical
    simp [stopTime, hn]
  exact ⟨hn, ht, by rw [reportedEvidence, ht, Option.map_none]⟩

end Sampler

/-! ## Probability of a zero-only initial cloud -/

section Probability
variable [MeasurableSpace E]

/-- The initial clouds all of whose scores are zero. -/
def zeroCloud (L : E → ℝ) (n : ℕ) : Set (Label n → E) := {x | ∀ i, L (x i) = 0}

omit [MeasurableSpace E] in
theorem zeroCloud_eq_pi (L : E → ℝ) (n : ℕ) :
    zeroCloud L n = Set.univ.pi fun _ : Label n => {x | L x = 0} := by
  ext x
  simp [zeroCloud]

theorem measurableSet_zeroSet {L : E → ℝ} (hL : Measurable L) :
    MeasurableSet {x | L x = 0} :=
  hL (measurableSet_singleton 0)

theorem measurableSet_zeroCloud {L : E → ℝ} (hL : Measurable L) (n : ℕ) :
    MeasurableSet (zeroCloud L n) := by
  rw [zeroCloud_eq_pi]
  exact MeasurableSet.univ_pi fun _ => measurableSet_zeroSet hL

/-- **Probability of a zero-only cloud.** For `n + 2` independent draws from
`π` the event that every score is zero has measure `(π {L = 0}) ^ (n + 2)`.
No measurability of the score is needed. -/
theorem pi_zeroCloud (π : Measure E) [SigmaFinite π] (L : E → ℝ) (n : ℕ) :
    (Measure.pi fun _ : Label n => π) (zeroCloud L n) = (π {x | L x = 0}) ^ (n+2) := by
  rw [zeroCloud_eq_pi, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The zero-only cloud has positive probability when the zero set has
positive prior mass. -/
theorem pi_zeroCloud_pos (π : Measure E) [SigmaFinite π] {L : E → ℝ} (n : ℕ)
    (hpos : 0 < π {x | L x = 0}) :
    0 < (Measure.pi fun _ : Label n => π) (zeroCloud L n) := by
  rw [pi_zeroCloud]
  exact ENNReal.pow_pos hpos _

/-- The prior mass of the zero set is the atom of the score law at zero. -/
theorem map_score_zero (π : Measure E) {L : E → ℝ} (hL : Measurable L) :
    π.map L {0} = π {x | L x = 0} :=
  Measure.map_apply hL (measurableSet_singleton 0)

/-- The probability of a zero-only cloud in terms of the atom of the score
law at zero. -/
theorem pi_zeroCloud_atom (π : Measure E) [SigmaFinite π] {L : E → ℝ} (hL : Measurable L)
    (n : ℕ) :
    (Measure.pi fun _ : Label n => π) (zeroCloud L n) = (π.map L {0}) ^ (n+2) := by
  rw [pi_zeroCloud, map_score_zero π hL]

/-- The zero-only cloud has positive probability when the score law has a
positive atom at zero. -/
theorem pi_zeroCloud_pos_of_atom (π : Measure E) [SigmaFinite π] {L : E → ℝ}
    (hL : Measurable L) (n : ℕ) (hatom : 0 < π.map L {0}) :
    0 < (Measure.pi fun _ : Label n => π) (zeroCloud L n) :=
  pi_zeroCloud_pos π n (by rwa [← map_score_zero π hL])

omit [MeasurableSpace E] in
/-- For a nonnegative score the zero set is the complement of the positive
region. -/
theorem zeroSet_eq_compl_positiveSet {L : E → ℝ} (h0 : ∀ x, 0 ≤ L x) :
    {x | L x = 0} = (positiveSet L)ᶜ := by
  ext x
  change L x = 0 ↔ ¬ 0 < L x
  exact ⟨fun h => not_lt.mpr h.le, fun h => le_antisymm (not_lt.mp h) (h0 x)⟩

/-- For a probability prior and a nonnegative measurable score, the
zero-only cloud has probability `(1 - α) ^ (n + 2)` with `α` the prior mass
of the positive region. -/
theorem real_zeroCloud (π : Measure E) [IsProbabilityMeasure π] {L : E → ℝ}
    (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) (n : ℕ) :
    (Measure.pi fun _ : Label n => π).real (zeroCloud L n) =
      (1 - (π {x | 0 < L x}).toReal) ^ (n+2) := by
  have hS : MeasurableSet (positiveSet L) := measurableSet_positiveSet hL
  have hc : π {x | L x = 0} = 1 - π (positiveSet L) := by
    rw [zeroSet_eq_compl_positiveSet h0, prob_compl_eq_one_sub hS]
  rw [measureReal_def, pi_zeroCloud, ENNReal.toReal_pow, hc,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  rfl

section Run
variable {Ω : Type*} [MeasurableSpace Ω] {L : E → ℝ} {n : ℕ}
  {X : Ω → ℕ → Label n → E} {dead : Ω → ℕ → E}

/-- **Lower bound for the miss of the copying rule.** Consider any run whose
initial cloud is almost everywhere measurable with the product law of
`n + 2` independent draws from `π`, in which on every stream each state at
index `k + 1` is copied from a state at index `k` and each deleted state is
taken from the current cloud. The event on which the dead sum and live
remainder vanish at every index and no strict post-replacement hit occurs
for any tolerance has outer measure at least `(π {L = 0}) ^ (n + 2)`. Only
the initial cloud needs measurability. -/
theorem zeroCopy_miss_lower (μ : Measure Ω) (π : Measure E) [SigmaFinite π]
    (hL : Measurable L)
    (hcopy : ∀ ω k i, ∃ j, X ω (k+1) i = X ω k j)
    (hdead : ∀ ω k, ∃ i, dead ω (k+1) = X ω k i)
    (hX : AEMeasurable (fun ω => X ω 0) μ)
    (hinit : μ.map (fun ω => X ω 0) = Measure.pi fun _ : Label n => π) :
    (π {x | L x = 0}) ^ (n+2) ≤
      μ {ω | (∀ k, copyDeadSum L n (dead ω) k = 0 ∧ copyLiveRemainder L n (X ω) k = 0) ∧
        ∀ δ : ℝ, ¬ copyStopExists L n (X ω) (dead ω) δ} := by
  rw [← pi_zeroCloud π L n, ← hinit,
    Measure.map_apply_of_aemeasurable hX (measurableSet_zeroCloud hL n)]
  exact measure_mono fun ω hω => zeroCopy_obstruction (hcopy ω) (hdead ω) hω

/-- **No almost sure hit.** Under the hypotheses of `zeroCopy_miss_lower`,
if the zero set of the score has positive prior mass then for each real
tolerance the strict post-replacement hit is not almost sure. -/
theorem zeroCopy_not_ae_hit (μ : Measure Ω) (π : Measure E) [SigmaFinite π]
    (hL : Measurable L)
    (hcopy : ∀ ω k i, ∃ j, X ω (k+1) i = X ω k j)
    (hdead : ∀ ω k, ∃ i, dead ω (k+1) = X ω k i)
    (hX : AEMeasurable (fun ω => X ω 0) μ)
    (hinit : μ.map (fun ω => X ω 0) = Measure.pi fun _ : Label n => π)
    (hpos : 0 < π {x | L x = 0}) (δ : ℝ) :
    ¬ ∀ᵐ ω ∂μ, copyStopExists L n (X ω) (dead ω) δ := by
  intro h
  have hz : μ {ω | ¬ copyStopExists L n (X ω) (dead ω) δ} = 0 := ae_iff.mp h
  have hl := zeroCopy_miss_lower μ π hL hcopy hdead hX hinit
  have hm : μ {ω | (∀ k, copyDeadSum L n (dead ω) k = 0 ∧
        copyLiveRemainder L n (X ω) k = 0) ∧
        ∀ δ : ℝ, ¬ copyStopExists L n (X ω) (dead ω) δ} ≤
      μ {ω | ¬ copyStopExists L n (X ω) (dead ω) δ} :=
    measure_mono fun ω hω => hω.2 δ
  have hp : 0 < (π {x | L x = 0}) ^ (n+2) := ENNReal.pow_pos hpos _
  exact absurd (hl.trans (hm.trans hz.le)) (not_le.mpr hp)

end Run

/-- An initial cloud drawn independently of the remaining noise has the
product law as its first marginal. -/
theorem map_fst_initialCloud {Ω' : Type*} [MeasurableSpace Ω'] (π : Measure E)
    [SigmaFinite π] (ν : Measure Ω') [IsProbabilityMeasure ν] (n : ℕ) :
    ((Measure.pi fun _ : Label n => π).prod ν).map Prod.fst =
      Measure.pi fun _ : Label n => π := by
  rw [Measure.map_fst_prod, measure_univ, one_smul]

/-- The initial cloud of the original sampler has probability
`(prior {L = 0}) ^ (n + 2)` of consisting of zeros only. -/
theorem runLaw_zeroCloud {d : ℕ} (M : SamplerData d) (n : ℕ) :
    runLaw M n {ω | ∀ i, M.likelihood (ω.1 i) = 0} =
      (M.prior {x | M.likelihood x = 0}) ^ (n+2) := by
  have hm : (runLaw M n).map Prod.fst = Measure.pi fun _ : Label n => M.prior :=
    map_fst_initialCloud M.prior _ n
  rw [← pi_zeroCloud M.prior M.likelihood n, ← hm,
    Measure.map_apply measurable_fst (measurableSet_zeroCloud M.likelihood_measurable n)]
  rfl

end Probability

end ParticleReview.RandomRank
