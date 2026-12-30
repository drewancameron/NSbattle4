module

public import ParticleMenuNative

/-! # Reported numbers on the target row of a family of moves

All quantities here are read from the target cloud `D.targetLive` and the
target deletions `D.targetDeleted` alone. The marks live on the target state
space and need not factor through the encoding. No coupling with the auxiliary
adaptive row is made in this file.

The completed total uses the exact deletion widths and every live copy after
the last replacement. The gap tested after completing event k, including its
replacement, is the live remainder minus δ times the marked dead sum. The index
is the first k ≥ 1 with a strictly negative gap. Equality continues the run.
No hit is assumed. A stream without a hit reports the fallback index zero,
which is never a hit index, so the index itself records the miss. The ratio
has value zero when its denominator vanishes.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Menu.Lift
open Conull

variable {d : ℕ} {E : Type*} [MeasurableSpace E] {ι : Type} [MeasurableSpace ι]
  {M : Model d} {π : Measure E} {z : E → ℝ} {K : ι → Fin M.T → Kernel E E}
  (D : Lift M π z K) (C : Selector E ι) {f u : E → ℝ} {δ : ℝ}

/-! ## Definitions -/

/-- Mean of the mark over all labels of the target cloud after k replacements.
Every live copy contributes, including surviving copies on the boundary. -/
def targetLiveMean (n : ℕ) (ζ : TargetNoise M E n) (k : ℕ) (f : E → ℝ) : ℝ :=
  (∑ i, f (D.targetLive C n ζ k i)) / (n+2 : ℝ)

/-- Marked dead sum through event k with the exact deletion widths. -/
def targetDeadSum (n : ℕ) (ζ : TargetNoise M E n) (k : ℕ) (f : E → ℝ) : ℝ :=
  ∑ i ∈ Finset.range k, eventWeight n (i+1) * f (D.targetDeleted C n ζ (i+1))

/-- Exact completed total at event k, with its post-replacement live mean. -/
def targetTotal (n : ℕ) (ζ : TargetNoise M E n) (k : ℕ) (f : E → ℝ) : ℝ :=
  D.targetDeadSum C n ζ k f + remainingWeight n k * D.targetLiveMean C n ζ k f

/-- The signed gap for the mark f tested after completing event k, including
its replacement. -/
def targetGap (f : E → ℝ) (δ : ℝ) (n : ℕ) (ζ : TargetNoise M E n) (k : ℕ) : ℝ :=
  remainingWeight n k * D.targetLiveMean C n ζ k f - δ * D.targetDeadSum C n ζ k f

/-- Some completed event k ≥ 1 has a strictly negative gap. -/
def targetHit (f : E → ℝ) (δ : ℝ) (n : ℕ) (ζ : TargetNoise M E n) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ D.targetGap C f δ n ζ k < 0

/-- First strict post-replacement hit, with zero reserved for a miss. -/
def targetIndex (f : E → ℝ) (δ : ℝ) (n : ℕ) (ζ : TargetNoise M E n) : ℕ := by
  classical
  exact if h : D.targetHit C f δ n ζ then Nat.find h else 0

/-- Exact completed ratio at event k, with value zero for a zero denominator. -/
def targetPosterior (f u : E → ℝ) (n : ℕ) (ζ : TargetNoise M E n) (k : ℕ) : ℝ :=
  if D.targetTotal C n ζ k f = 0 then 0
  else D.targetTotal C n ζ k (fun x => f x * u x) / D.targetTotal C n ζ k f

/-! ## Elementary identities -/

theorem targetLiveMean_eq_population (n : ℕ) (ζ : TargetNoise M E n) (k : ℕ) (f : E → ℝ) :
    D.targetLiveMean C n ζ k f = (∑ i, f (D.targetLive C n ζ k i)) / population n := rfl

@[simp] theorem targetDeadSum_zero (n : ℕ) (ζ : TargetNoise M E n) (f : E → ℝ) :
    D.targetDeadSum C n ζ 0 f = 0 := by
  simp [targetDeadSum]

theorem targetDeadSum_succ (n : ℕ) (ζ : TargetNoise M E n) (k : ℕ) (f : E → ℝ) :
    D.targetDeadSum C n ζ (k+1) f = D.targetDeadSum C n ζ k f +
      eventWeight n (k+1) * f (D.targetDeleted C n ζ (k+1)) := by
  simp [targetDeadSum, Finset.sum_range_succ]

/-- At index zero the total is the mean of the initial target cloud. -/
@[simp] theorem targetTotal_zero (n : ℕ) (ζ : TargetNoise M E n) (f : E → ℝ) :
    D.targetTotal C n ζ 0 f = D.targetLiveMean C n ζ 0 f := by
  simp [targetTotal, targetDeadSum, remainingWeight]

theorem targetLiveMean_zero (n : ℕ) (ζ : TargetNoise M E n) (f : E → ℝ) :
    D.targetLiveMean C n ζ 0 f = (∑ i, f (ζ.1 i)) / (n+2 : ℝ) := rfl

/-- The gap is the total minus (1+δ) times the marked dead sum. -/
theorem targetGap_eq_total_sub (f : E → ℝ) (δ : ℝ) (n : ℕ) (ζ : TargetNoise M E n) (k : ℕ) :
    D.targetGap C f δ n ζ k = D.targetTotal C n ζ k f - (1 + δ) * D.targetDeadSum C n ζ k f := by
  simp only [targetGap, targetTotal]
  ring

theorem targetPosterior_of_zero (u : E → ℝ) {n : ℕ} {ζ : TargetNoise M E n} {k : ℕ}
    (h : D.targetTotal C n ζ k f = 0) : D.targetPosterior C f u n ζ k = 0 := by
  rw [targetPosterior, ite_eq_left h]

theorem targetPosterior_of_ne_zero (u : E → ℝ) {n : ℕ} {ζ : TargetNoise M E n} {k : ℕ}
    (h : D.targetTotal C n ζ k f ≠ 0) : D.targetPosterior C f u n ζ k =
      D.targetTotal C n ζ k (fun x => f x * u x) / D.targetTotal C n ζ k f := by
  rw [targetPosterior, ite_eq_right h]

/-- The fallback agrees with real division, which already returns zero at a
zero denominator. -/
theorem targetPosterior_eq_div (f u : E → ℝ) (n : ℕ) (ζ : TargetNoise M E n) (k : ℕ) :
    D.targetPosterior C f u n ζ k =
      D.targetTotal C n ζ k (fun x => f x * u x) / D.targetTotal C n ζ k f := by
  by_cases h : D.targetTotal C n ζ k f = 0
  · rw [D.targetPosterior_of_zero C u h, h, div_zero]
  · exact D.targetPosterior_of_ne_zero C u h

/-! ## The first hit and the fallback -/

theorem targetIndex_spec {n : ℕ} {ζ : TargetNoise M E n} (h : D.targetHit C f δ n ζ) :
    1 ≤ D.targetIndex C f δ n ζ ∧ D.targetGap C f δ n ζ (D.targetIndex C f δ n ζ) < 0 := by
  classical
  simpa only [targetIndex, dite_eq_left h] using Nat.find_spec h

theorem targetIndex_le_of_hit {n : ℕ} {ζ : TargetNoise M E n} {k : ℕ} (hk : 1 ≤ k)
    (hlt : D.targetGap C f δ n ζ k < 0) : D.targetIndex C f δ n ζ ≤ k := by
  classical
  have h : D.targetHit C f δ n ζ := ⟨k, hk, hlt⟩
  simpa only [targetIndex, dite_eq_left h] using Nat.find_min' h ⟨hk, hlt⟩

theorem targetIndex_of_not_hit {n : ℕ} {ζ : TargetNoise M E n}
    (h : ¬ D.targetHit C f δ n ζ) : D.targetIndex C f δ n ζ = 0 := by
  classical
  simp only [targetIndex, dite_eq_right h]

/-- The fallback value identifies the miss exactly, since a hit index is at least one. -/
theorem targetIndex_eq_zero_iff {n : ℕ} {ζ : TargetNoise M E n} :
    D.targetIndex C f δ n ζ = 0 ↔ ¬ D.targetHit C f δ n ζ := by
  refine ⟨fun h0 h => ?_, D.targetIndex_of_not_hit C⟩
  have h1 := (D.targetIndex_spec C h).1
  omega

theorem targetIndex_pos_iff {n : ℕ} {ζ : TargetNoise M E n} :
    1 ≤ D.targetIndex C f δ n ζ ↔ D.targetHit C f δ n ζ := by
  rw [← not_iff_not, ← D.targetIndex_eq_zero_iff C]
  omega

/-- Before the first hit the run continues, including at equality. -/
theorem targetGap_nonneg_of_lt_targetIndex {n : ℕ} {ζ : TargetNoise M E n} {j : ℕ}
    (hj : 1 ≤ j) (hlt : j < D.targetIndex C f δ n ζ) : 0 ≤ D.targetGap C f δ n ζ j :=
  le_of_not_gt fun h => (D.targetIndex_le_of_hit C hj h).not_gt hlt

theorem targetIndex_le_iff (n : ℕ) (ζ : TargetNoise M E n) (k : ℕ) :
    D.targetIndex C f δ n ζ ≤ k ↔ ¬ D.targetHit C f δ n ζ ∨
      ∃ j ∈ Icc 1 k, D.targetGap C f δ n ζ j < 0 := by
  constructor
  · intro hle
    by_cases h : D.targetHit C f δ n ζ
    · exact Or.inr ⟨_, ⟨(D.targetIndex_spec C h).1, hle⟩, (D.targetIndex_spec C h).2⟩
    · exact Or.inl h
  · rintro (h | ⟨j, ⟨hj, hjk⟩, hlt⟩)
    · rw [D.targetIndex_of_not_hit C h]
      exact Nat.zero_le k
    · exact (D.targetIndex_le_of_hit C hj hlt).trans hjk

/-- The index is determined by the whole sequence of gaps. Two streams on
the same row with matching gaps at every k ≥ 1 report the same index,
even with different marks and tolerances. -/
theorem targetIndex_eq_of_gap_eq {n : ℕ} {ζ ζ' : TargetNoise M E n} {f' : E → ℝ} {δ' : ℝ}
    (h : ∀ k, 1 ≤ k → D.targetGap C f δ n ζ k = D.targetGap C f' δ' n ζ' k) :
    D.targetIndex C f δ n ζ = D.targetIndex C f' δ' n ζ' := by
  have hiff : D.targetHit C f δ n ζ ↔ D.targetHit C f' δ' n ζ' :=
    exists_congr fun k => and_congr_right fun hk => by rw [h k hk]
  by_cases hh : D.targetHit C f δ n ζ
  · have hh' := hiff.mp hh
    obtain ⟨h1, h2⟩ := D.targetIndex_spec C hh
    obtain ⟨h3, h4⟩ := D.targetIndex_spec C hh'
    refine le_antisymm (D.targetIndex_le_of_hit C h3 ?_) (D.targetIndex_le_of_hit C h1 ?_)
    · rw [h _ h3]
      exact h4
    · rw [← h _ h1]
      exact h2
  · rw [D.targetIndex_of_not_hit C hh, D.targetIndex_of_not_hit C fun h' => hh (hiff.mpr h')]

/-! ## Measurability from finite index events -/

section Measurability
variable [D.Joint]

theorem measurable_targetLiveMean (n k : ℕ) (hf : Measurable f) :
    Measurable (fun ζ => D.targetLiveMean C n ζ k f) :=
  (Finset.measurable_fun_sum _ fun i _ =>
    hf.comp ((measurable_pi_apply i).comp (D.measurable_targetLive C n k))).div_const _

theorem measurable_targetDeadSum (n k : ℕ) (hf : Measurable f) :
    Measurable (fun ζ => D.targetDeadSum C n ζ k f) :=
  Finset.measurable_fun_sum _ fun i _ =>
    (hf.comp (D.measurable_targetDeleted C n (i+1))).const_mul _

theorem measurable_targetTotal (n k : ℕ) (hf : Measurable f) :
    Measurable (fun ζ => D.targetTotal C n ζ k f) :=
  (D.measurable_targetDeadSum C n k hf).add
    ((D.measurable_targetLiveMean C n k hf).const_mul _)

theorem measurable_targetGap (hf : Measurable f) (δ : ℝ) (n k : ℕ) :
    Measurable (fun ζ => D.targetGap C f δ n ζ k) :=
  ((D.measurable_targetLiveMean C n k hf).const_mul _).sub
    ((D.measurable_targetDeadSum C n k hf).const_mul δ)

theorem measurableSet_targetGap_neg (hf : Measurable f) (δ : ℝ) (n k : ℕ) :
    MeasurableSet {ζ | D.targetGap C f δ n ζ k < 0} :=
  measurableSet_lt (D.measurable_targetGap C hf δ n k) measurable_const

/-- The hit event is measurable for every measurable mark and every real tolerance. -/
theorem measurableSet_targetHit (hf : Measurable f) (δ : ℝ) (n : ℕ) :
    MeasurableSet {ζ | D.targetHit C f δ n ζ} := by
  have he : {ζ | D.targetHit C f δ n ζ} =
      ⋃ k : ℕ, {ζ | 1 ≤ k ∧ D.targetGap C f δ n ζ k < 0} := by
    ext ζ
    simp only [targetHit, mem_ofPred_eq, mem_iUnion]
  rw [he]
  exact MeasurableSet.iUnion fun k =>
    (MeasurableSet.const _).inter (D.measurableSet_targetGap_neg C hf δ n k)

/-- The first strict hit with its fallback is a measurable index for every
measurable mark and every real tolerance. No hit is assumed on any stream. -/
theorem measurable_targetIndex (hf : Measurable f) (δ : ℝ) (n : ℕ) :
    Measurable (fun ζ => D.targetIndex C f δ n ζ) := by
  apply measurable_of_Iic
  intro k
  have he : (fun ζ => D.targetIndex C f δ n ζ) ⁻¹' Iic k = {ζ | D.targetHit C f δ n ζ}ᶜ ∪
      ⋃ j ∈ Icc 1 k, {ζ | D.targetGap C f δ n ζ j < 0} := by
    ext ζ
    simp only [mem_preimage, mem_Iic, D.targetIndex_le_iff C, mem_union, mem_compl_iff,
      mem_ofPred_eq, mem_iUnion, exists_prop]
  rw [he]
  exact (D.measurableSet_targetHit C hf δ n).compl.union
    (MeasurableSet.biUnion (Set.to_countable _) fun j _ => D.measurableSet_targetGap_neg C hf δ n j)

theorem measurable_targetPosterior (n k : ℕ) (hf : Measurable f) (hu : Measurable u) :
    Measurable (fun ζ => D.targetPosterior C f u n ζ k) := by
  simp only [D.targetPosterior_eq_div C]
  exact (D.measurable_targetTotal C n k (hf.mul hu)).div (D.measurable_targetTotal C n k hf)

/-! ## Evaluation at a measurable random index -/

theorem measurable_targetLiveMean_index (hf : Measurable f) {n : ℕ}
    {J : TargetNoise M E n → ℕ} (hJ : Measurable J) :
    Measurable (fun ζ => D.targetLiveMean C n ζ (J ζ) f) :=
  (measurable_from_prod_countable_left
    (f := fun q : TargetNoise M E n × ℕ => D.targetLiveMean C n q.1 q.2 f)
    (fun k => D.measurable_targetLiveMean C n k hf)).comp (measurable_id.prodMk hJ)

theorem measurable_targetDeadSum_index (hf : Measurable f) {n : ℕ}
    {J : TargetNoise M E n → ℕ} (hJ : Measurable J) :
    Measurable (fun ζ => D.targetDeadSum C n ζ (J ζ) f) :=
  (measurable_from_prod_countable_left
    (f := fun q : TargetNoise M E n × ℕ => D.targetDeadSum C n q.1 q.2 f)
    (fun k => D.measurable_targetDeadSum C n k hf)).comp (measurable_id.prodMk hJ)

theorem measurable_targetTotal_index (hf : Measurable f) {n : ℕ}
    {J : TargetNoise M E n → ℕ} (hJ : Measurable J) :
    Measurable (fun ζ => D.targetTotal C n ζ (J ζ) f) :=
  (measurable_from_prod_countable_left
    (f := fun q : TargetNoise M E n × ℕ => D.targetTotal C n q.1 q.2 f)
    (fun k => D.measurable_targetTotal C n k hf)).comp (measurable_id.prodMk hJ)

theorem measurable_targetPosterior_index (hf : Measurable f) (hu : Measurable u) {n : ℕ}
    {J : TargetNoise M E n → ℕ} (hJ : Measurable J) :
    Measurable (fun ζ => D.targetPosterior C f u n ζ (J ζ)) :=
  (measurable_from_prod_countable_left
    (f := fun q : TargetNoise M E n × ℕ => D.targetPosterior C f u n q.1 q.2)
    (fun k => D.measurable_targetPosterior C n k hf hu)).comp (measurable_id.prodMk hJ)

/-- The total reported at the first strict hit, with the initial mean on a miss. -/
theorem measurable_targetTotal_targetIndex (hf : Measurable f) {g : E → ℝ} (hg : Measurable g)
    (δ : ℝ) (n : ℕ) :
    Measurable (fun ζ => D.targetTotal C n ζ (D.targetIndex C f δ n ζ) g) :=
  D.measurable_targetTotal_index C hg (D.measurable_targetIndex C hf δ n)

/-- The ratio reported at the first strict hit of a possibly different mark. -/
theorem measurable_targetPosterior_targetIndex {g : E → ℝ} (hg : Measurable g)
    (hf : Measurable f) (hu : Measurable u) (δ : ℝ) (n : ℕ) :
    Measurable (fun ζ => D.targetPosterior C f u n ζ (D.targetIndex C g δ n ζ)) :=
  D.measurable_targetPosterior_index C hf hu (D.measurable_targetIndex C hg δ n)

end Measurability

/-- On a miss the reported index is zero and the reported total is the mean of
the initial target cloud. -/
theorem targetTotal_targetIndex_of_not_hit {n : ℕ} {ζ : TargetNoise M E n}
    (h : ¬ D.targetHit C f δ n ζ) (g : E → ℝ) :
    D.targetTotal C n ζ (D.targetIndex C f δ n ζ) g = D.targetLiveMean C n ζ 0 g := by
  rw [D.targetIndex_of_not_hit C h, D.targetTotal_zero C]

end ParticleReview.Menu.Lift
