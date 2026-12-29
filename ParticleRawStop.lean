module

public import ParticleAdaptiveObservations
public import ParticlePayoffGap
import all StoppingConsistency

/-! # Phase 4. The first strict evidence stop on adaptive rows

The stop is the first completed event k ≥ 1 with R_k < δ S_k, using the exact
deletion widths and the whole live population after replacement. Equality
continues the run. A hit exists on every stream, including rows whose first
covariance fit is singular, since the first dead increment is strictly positive
and the remainder is at most the remaining weight.

The localization is deterministic. If the signed gap is uniformly close to its
fluid centre on the event grid through a horizon beyond the unique crossing,
the first hit lies in the chosen neighbourhood of the crossing. Strict decrease
of the fluid gap replaces continuity of the first-hit functional. The only
probabilistic input is uniform consistency of the gap on that grid.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set NestedSampling
open scoped Topology
namespace ParticleReview

private theorem measurable_at_index {Ω : Type*} [MeasurableSpace Ω] (W : Ω → ℕ → ℝ)
    {K : Ω → ℕ} (hK : Measurable K) (h : ∀ k, Measurable (fun ω => W ω k)) :
    Measurable (fun ω => W ω (K ω)) :=
  (measurable_from_prod_countable_left (f := fun p : Ω × ℕ => W p.1 p.2) h).comp
    (measurable_id.prodMk hK)

section Grid
variable {d : ℕ} (M : Model d)

/-- Uniform consistency of an event-indexed statistic on the grid through H. The
supremum over events is inside the probability. Events beyond H are unconstrained. -/
def GridLLN (X : (n : ℕ) → Noise M.toSamplerData n → ℕ → ℝ) (c : ℝ → ℝ) (H : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → Tendsto (fun n => runLaw M.toSamplerData n
    {ω | ∃ k : ℕ, (k : ℝ) / population n ≤ H ∧
      η ≤ |X n ω k - c (k / population n)|}) atTop (𝓝 0)

end Grid

namespace AdaptiveRule
variable {d m l : ℕ} {M : Model d} (A : AdaptiveRule M) {δ H t : ℝ}

/-! ## Deterministic bounds and existence on every stream -/

theorem dead_succ (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    A.dead n ω (k+1) = A.dead n ω k +
      eventWeight n (k+1) * M.likelihood (A.deleted n ω (k+1)) := by
  simp only [dead, Finset.sum_range_succ]

/-- Every deletion adds a strictly positive amount. -/
theorem dead_lt_succ (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    A.dead n ω k < A.dead n ω (k+1) := by
  rw [dead_succ]
  exact lt_add_of_pos_right _ (mul_pos (eventWeight_succ_pos n k) (M.likelihood_pos _))

theorem monotone_dead (n : ℕ) (ω : Noise M.toSamplerData n) : Monotone (A.dead n ω) :=
  monotone_nat_of_le_succ fun k => (A.dead_lt_succ n ω k).le

theorem dead_zero (n : ℕ) (ω : Noise M.toSamplerData n) : A.dead n ω 0 = 0 := by
  simp [dead]

theorem dead_pos (n : ℕ) (ω : Noise M.toSamplerData n) {k : ℕ} (hk : 1 ≤ k) :
    0 < A.dead n ω k :=
  ((A.dead_zero n ω).symm.trans_lt (A.dead_lt_succ n ω 0)).trans_le (A.monotone_dead n ω hk)

theorem dead_mem (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    A.dead n ω k ∈ Icc 0 (1 - remainingWeight n k) := by
  unfold dead
  refine ⟨Finset.sum_nonneg fun i _ =>
    mul_nonneg (eventWeight_succ_pos n i).le (M.likelihood_pos _).le, ?_⟩
  rw [← sum_eventWeight]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_of_le_one_right (eventWeight_succ_pos n i).le (M.likelihood_le_one _)

/-- The post-replacement live likelihood mean counts every copy. -/
theorem liveMean_likelihood_mem (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    A.liveMean n ω k M.likelihood ∈ Icc 0 1 := by
  refine ⟨div_nonneg (Finset.sum_nonneg fun _ _ => (M.likelihood_pos _).le) (by positivity), ?_⟩
  apply (div_le_iff₀ (by positivity : 0 < (n+2 : ℝ))).mpr
  exact (Finset.sum_le_sum fun _ _ => M.likelihood_le_one _).trans_eq (by simp [Label])

theorem remainder_mem (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    A.remainder n ω k ∈ Icc 0 (remainingWeight n k) := by
  obtain ⟨h0, h1⟩ := A.liveMean_likelihood_mem n ω k
  have hw : 0 ≤ remainingWeight n k := (Real.exp_pos _).le
  exact ⟨mul_nonneg hw h0, mul_le_of_le_one_right hw h1⟩

theorem totalAtIndex_mem (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    A.totalAtIndex n ω k ∈ Icc 0 1 := by
  obtain ⟨hd, hd'⟩ := A.dead_mem n ω k
  obtain ⟨hr, hr'⟩ := A.remainder_mem n ω k
  unfold totalAtIndex
  exact ⟨by linarith, by linarith⟩

theorem evidence_mem (M : Model d) : M.evidence ∈ Ioc 0 1 :=
  ⟨(remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl,
    (integral_mono M.integrable_likelihood (integrable_const (1 : ℝ))
      M.likelihood_le_one).trans_eq (by simp)⟩

theorem abs_totalAtIndex_sub_evidence_le (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    |A.totalAtIndex n ω k - M.evidence| ≤ 1 := by
  obtain ⟨h0, h1⟩ := A.totalAtIndex_mem n ω k
  obtain ⟨hz, hz1⟩ := evidence_mem M
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A strict hit exists on every stream for every positive tolerance. No
exceptional set is removed, so singular fits and tied survivors are included. -/
theorem hitExists_of_pos (hδ : 0 < δ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    A.hitExists n ω δ := by
  have htarget := mul_pos hδ (A.dead_pos n ω le_rfl)
  obtain ⟨j, hj⟩ := exists_nat_gt (-(Real.log (δ * A.dead n ω 1) * (n+2 : ℝ)))
  have hweight : remainingWeight n (j+1) < δ * A.dead n ω 1 := by
    unfold remainingWeight
    conv_rhs => rw [← Real.exp_log htarget]
    apply Real.exp_lt_exp.mpr
    apply (div_lt_iff₀ (by positivity : 0 < (n+2 : ℝ))).mpr
    push_cast
    linarith
  exact ⟨j+1, by omega, ((A.remainder_mem n ω (j+1)).2.trans_lt hweight).trans_le
    (mul_le_mul_of_nonneg_left (A.monotone_dead n ω (by omega)) hδ.le)⟩

/-! ## The first hit -/

theorem hitIndex_spec {n : ℕ} {ω : Noise M.toSamplerData n} (h : A.hitExists n ω δ) :
    1 ≤ A.hitIndex n ω δ ∧
      A.remainder n ω (A.hitIndex n ω δ) < δ * A.dead n ω (A.hitIndex n ω δ) := by
  classical
  simpa only [hitIndex, dite_eq_left h] using Nat.find_spec h

theorem hitIndex_le_of_hit {n : ℕ} {ω : Noise M.toSamplerData n} {k : ℕ} (hk : 1 ≤ k)
    (hlt : A.remainder n ω k < δ * A.dead n ω k) : A.hitIndex n ω δ ≤ k := by
  classical
  have h : A.hitExists n ω δ := ⟨k, hk, hlt⟩
  simpa only [hitIndex, dite_eq_left h] using Nat.find_min' h ⟨hk, hlt⟩

theorem hitIndex_of_not_exists {n : ℕ} {ω : Noise M.toSamplerData n}
    (h : ¬ A.hitExists n ω δ) : A.hitIndex n ω δ = 0 := by
  classical
  simp only [hitIndex, dite_eq_right h]

/-- Before the first hit the run continues, including at equality. -/
theorem le_remainder_of_lt_hitIndex {n : ℕ} {ω : Noise M.toSamplerData n} {j : ℕ}
    (hj : 1 ≤ j) (hlt : j < A.hitIndex n ω δ) :
    δ * A.dead n ω j ≤ A.remainder n ω j :=
  le_of_not_gt fun h => (A.hitIndex_le_of_hit hj h).not_gt hlt

theorem hitIndex_le_iff (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    A.hitIndex n ω δ ≤ k ↔ ¬ A.hitExists n ω δ ∨
      ∃ j ∈ Icc 1 k, A.remainder n ω j < δ * A.dead n ω j := by
  constructor
  · intro hle
    by_cases h : A.hitExists n ω δ
    · exact Or.inr ⟨_, ⟨(A.hitIndex_spec h).1, hle⟩, (A.hitIndex_spec h).2⟩
    · exact Or.inl h
  · rintro (h | ⟨j, ⟨hj, hjk⟩, hlt⟩)
    · rw [A.hitIndex_of_not_exists h]
      exact Nat.zero_le k
    · exact (A.hitIndex_le_of_hit hj hlt).trans hjk

/-! ## Measurability from finite index events -/

theorem measurable_dead (n k : ℕ) : Measurable (fun ω => A.dead n ω k) :=
  Finset.measurable_fun_sum _ fun i _ =>
    (M.toSamplerData.likelihood_measurable.comp (A.measurable_deleted n (i+1))).const_mul _

theorem measurable_remainder (n k : ℕ) : Measurable (fun ω => A.remainder n ω k) :=
  ((Finset.measurable_fun_sum _ fun i _ => M.toSamplerData.likelihood_measurable.comp
    ((measurable_pi_apply i).comp (A.measurable_live n k))).div_const _).const_mul _

theorem measurable_totalAtIndex (n k : ℕ) : Measurable (fun ω => A.totalAtIndex n ω k) :=
  (A.measurable_dead n k).add (A.measurable_remainder n k)

theorem measurableSet_hit (n k : ℕ) (δ : ℝ) :
    MeasurableSet {ω | A.remainder n ω k < δ * A.dead n ω k} :=
  measurableSet_lt (A.measurable_remainder n k) ((A.measurable_dead n k).const_mul δ)

theorem measurableSet_hitExists (n : ℕ) (δ : ℝ) : MeasurableSet {ω | A.hitExists n ω δ} := by
  have he : {ω | A.hitExists n ω δ} =
      ⋃ k : ℕ, {ω | 1 ≤ k ∧ A.remainder n ω k < δ * A.dead n ω k} := by
    ext ω
    simp only [hitExists, mem_ofPred_eq, mem_iUnion]
  rw [he]
  exact MeasurableSet.iUnion fun k => (MeasurableSet.const _).inter (A.measurableSet_hit n k δ)

/-- The first hit is a measurable index for every real tolerance. -/
theorem measurable_hitIndex (n : ℕ) (δ : ℝ) : Measurable (fun ω => A.hitIndex n ω δ) := by
  apply measurable_of_Iic
  intro k
  have he : (fun ω => A.hitIndex n ω δ) ⁻¹' Iic k = {ω | A.hitExists n ω δ}ᶜ ∪
      ⋃ j ∈ Icc 1 k, {ω | A.remainder n ω j < δ * A.dead n ω j} := by
    ext ω
    simp only [mem_preimage, mem_Iic, A.hitIndex_le_iff, mem_union, mem_compl_iff,
      mem_ofPred_eq, mem_iUnion, exists_prop]
  rw [he]
  exact (A.measurableSet_hitExists n δ).compl.union
    (MeasurableSet.biUnion (Set.to_countable _) fun j _ => A.measurableSet_hit n j δ)

/-- The reported total at the first hit. -/
theorem measurable_stoppedTotal (n : ℕ) (δ : ℝ) :
    Measurable (fun ω => A.totalAtIndex n ω (A.hitIndex n ω δ)) :=
  measurable_at_index (A.totalAtIndex n) (A.measurable_hitIndex n δ) (A.measurable_totalAtIndex n)

theorem measurable_hitTime (n : ℕ) (δ : ℝ) :
    Measurable (fun ω => (A.hitIndex n ω δ : ℝ) / population n) :=
  ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (A.measurable_hitIndex n δ)).div_const _

/-! ## The signed gap and its localization -/

/-- The signed gap tested after completing event k, including its replacement. -/
def gap (n : ℕ) (ω : Noise M.toSamplerData n) (δ : ℝ) (k : ℕ) : ℝ :=
  A.remainder n ω k - δ * A.dead n ω k

/-- The particle-law input for first-hit consistency on the event grid through H. -/
def GapConsistent (δ H : ℝ) : Prop :=
  GridLLN M (fun n ω => A.gap n ω δ) (stoppingGapCentre M δ) H

/-- A small error on the grid forces the first strict hit into the chosen
neighbourhood of the crossing and before the horizon. The row gap need not be
monotone and the first-hit functional need not be continuous. -/
theorem localize (hδ : 0 < δ) (ht : 0 < t) (htH : t < H)
    (hcross : remainderCentre M t = δ * deadCentre M t) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in atTop, ∀ ω : Noise M.toSamplerData n,
      (∀ k : ℕ, (k : ℝ) / population n ≤ H →
        |A.gap n ω δ k - stoppingGapCentre M δ (k / population n)| < η) →
      (A.hitIndex n ω δ : ℝ) / population n ≤ H ∧
      |(A.hitIndex n ω δ : ℝ) / population n - t| < ε := by
  obtain ⟨a, ha, hat⟩ := exists_between (max_lt ht (sub_lt_self t hε))
  obtain ⟨b, htb, hb⟩ := exists_between (lt_min htH (lt_add_of_pos_right t hε))
  obtain ⟨c, htc, hcb⟩ := exists_between htb
  have ha' : 0 < a := (le_max_left _ _).trans_lt ha
  have haε : t - ε < a := (le_max_right _ _).trans_lt ha
  have hmono := NestedSampling.strictAntiOn_stoppingGapCentre M hδ
  have hzero : stoppingGapCentre M δ t = 0 := sub_eq_zero.mpr hcross
  have hleft : 0 < stoppingGapCentre M δ a := hzero ▸ hmono ha'.le ht.le hat
  have hright : stoppingGapCentre M δ c < 0 := hzero ▸ hmono ht.le (ht.trans htc).le htc
  let η := min (stoppingGapCentre M δ a) (-stoppingGapCentre M δ c)
  refine ⟨η, lt_min hleft (neg_pos.mpr hright), ?_⟩
  filter_upwards [NestedSampling.eventually_completed_between (ht.trans htc) hcb] with n hn
  intro ω good
  let j := completed n b
  let k := A.hitIndex n ω δ
  have hN : 0 < population n := by unfold population; positivity
  have hj : 0 < (j : ℝ) / population n := (ht.trans htc).trans hn.1
  have hj1 : 1 ≤ j := by
    by_contra! he
    have : j = 0 := by omega
    simp [this] at hj
  have hbH : b ≤ H := hb.le.trans (min_le_left _ _)
  have he := (abs_lt.mp (good j (hn.2.trans hbH))).2
  have hG := hmono.antitoneOn (ht.trans htc).le hj.le hn.1.le
  have hjhit : A.remainder n ω j < δ * A.dead n ω j := by
    have : η ≤ -stoppingGapCentre M δ c := min_le_right _ _
    unfold gap at he
    linarith
  have hkj : k ≤ j := A.hitIndex_le_of_hit hj1 hjhit
  have hkt : (k : ℝ) / population n ≤ b :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hkj) hN.le).trans hn.2
  have hk0 : 0 ≤ (k : ℝ) / population n := div_nonneg (Nat.cast_nonneg _) hN.le
  have hka : a < (k : ℝ) / population n := by
    by_contra! hle
    have hg := hmono.antitoneOn hk0 ha'.le hle
    have hl := (abs_lt.mp (good k (hkt.trans hbH))).1
    have hhit := (A.hitIndex_spec (A.hitExists_of_pos hδ n ω)).2
    have : η ≤ stoppingGapCentre M δ a := min_le_left _ _
    unfold gap at hl
    change A.remainder n ω k < δ * A.dead n ω k at hhit
    linarith
  have hbε := hb.trans_le (min_le_right _ _)
  exact ⟨hkt.trans hbH, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- Consistency of the uncapped first strict index in units of population. -/
theorem hitIndex_consistent (hδ : 0 < δ) (ht : 0 < t) (htH : t < H)
    (hcross : remainderCentre M t = δ * deadCentre M t)
    (hgap : A.GapConsistent δ H) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |(A.hitIndex n ω δ : ℝ) / population n - t|}) atTop (𝓝 0) := by
  obtain ⟨η, hη, hlocal⟩ := A.localize hδ ht htH hcross hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hgap η hη)
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [hlocal] with n hn
  apply measure_mono
  intro ω hbad
  by_contra hgood
  exact (hn ω fun k hk => lt_of_not_ge fun he => hgood ⟨k, hk, he⟩).2.not_ge hbad

/-- The probability that the first strict hit lies beyond the horizon vanishes. -/
theorem lateHit_vanishes (hδ : 0 < δ) (ht : 0 < t) (htH : t < H)
    (hcross : remainderCentre M t = δ * deadCentre M t) (hgap : A.GapConsistent δ H) :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | H < (A.hitIndex n ω δ : ℝ) / population n}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (A.hitIndex_consistent hδ ht htH hcross hgap (sub_pos.mpr htH))
    (fun _ => bot_le) (fun n => measure_mono ?_)
  intro ω (hω : H < (A.hitIndex n ω δ : ℝ) / population n)
  exact (sub_le_sub_right hω.le t).trans (le_abs_self _)

end AdaptiveRule
end ParticleReview
