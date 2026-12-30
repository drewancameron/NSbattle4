module

public import ParticleAdaptiveMarked
public import ParticleRawStop

/-! # The first strict post-replacement index for a general mark

For any mark f the gap tested after completing event k, including its
replacement, is the completed live remainder minus δ times the marked dead sum,
with the exact deletion widths and every live copy. The index is the first
k ≥ 1 with a strictly negative gap. Equality continues the run. No hit is
assumed. A stream without a hit reports the fallback index zero, which is never
a hit index, so the miss is recorded by the index itself. This allows marks with
structural zeros, where the marked dead sum can vanish along a whole stream.

The ranking, the seed choice and the replacement are those of the adaptive row
and do not depend on the mark. With f the likelihood this is the evidence stop
of `ParticleRawStop`.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set NestedSampling
namespace ParticleReview.AdaptiveRule

variable {d : ℕ} {M : Model d} (A : AdaptiveRule M) {f : Point d → ℝ} {δ : ℝ}

/-- The signed gap for the mark f tested after completing event k, including its
replacement. All live copies contribute. -/
def zeroGap (f : Point d → ℝ) (δ : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) : ℝ :=
  remainingWeight n k * A.liveMean n ω k f - δ * A.markedDeadSum n ω k f

/-- Some completed event k ≥ 1 has a strictly negative gap. -/
def zeroHit (f : Point d → ℝ) (δ : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ A.zeroGap f δ n ω k < 0

/-- First strict post-replacement hit, with zero reserved for a miss. -/
def zeroIndex (f : Point d → ℝ) (δ : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) : ℕ := by
  classical
  exact if h : A.zeroHit f δ n ω then Nat.find h else 0

/-! ## The first hit and the fallback -/

theorem zeroIndex_spec {n : ℕ} {ω : Noise M.toSamplerData n} (h : A.zeroHit f δ n ω) :
    1 ≤ A.zeroIndex f δ n ω ∧ A.zeroGap f δ n ω (A.zeroIndex f δ n ω) < 0 := by
  classical
  simpa only [zeroIndex, dite_eq_left h] using Nat.find_spec h

theorem zeroIndex_le_of_hit {n : ℕ} {ω : Noise M.toSamplerData n} {k : ℕ} (hk : 1 ≤ k)
    (hlt : A.zeroGap f δ n ω k < 0) : A.zeroIndex f δ n ω ≤ k := by
  classical
  have h : A.zeroHit f δ n ω := ⟨k, hk, hlt⟩
  simpa only [zeroIndex, dite_eq_left h] using Nat.find_min' h ⟨hk, hlt⟩

theorem zeroIndex_of_not_hit {n : ℕ} {ω : Noise M.toSamplerData n}
    (h : ¬ A.zeroHit f δ n ω) : A.zeroIndex f δ n ω = 0 := by
  classical
  simp only [zeroIndex, dite_eq_right h]

/-- The fallback value identifies the miss exactly, since a hit index is at least one. -/
theorem zeroIndex_eq_zero_iff {n : ℕ} {ω : Noise M.toSamplerData n} :
    A.zeroIndex f δ n ω = 0 ↔ ¬ A.zeroHit f δ n ω := by
  refine ⟨fun h0 h => ?_, A.zeroIndex_of_not_hit⟩
  have h1 := (A.zeroIndex_spec h).1
  omega

theorem zeroIndex_pos_iff {n : ℕ} {ω : Noise M.toSamplerData n} :
    1 ≤ A.zeroIndex f δ n ω ↔ A.zeroHit f δ n ω := by
  rw [← not_iff_not, ← A.zeroIndex_eq_zero_iff]
  omega

/-- Before the first hit the run continues, including at equality. -/
theorem zeroGap_nonneg_of_lt_zeroIndex {n : ℕ} {ω : Noise M.toSamplerData n} {j : ℕ}
    (hj : 1 ≤ j) (hlt : j < A.zeroIndex f δ n ω) : 0 ≤ A.zeroGap f δ n ω j :=
  le_of_not_gt fun h => (A.zeroIndex_le_of_hit hj h).not_gt hlt

theorem zeroIndex_le_iff (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    A.zeroIndex f δ n ω ≤ k ↔ ¬ A.zeroHit f δ n ω ∨
      ∃ j ∈ Icc 1 k, A.zeroGap f δ n ω j < 0 := by
  constructor
  · intro hle
    by_cases h : A.zeroHit f δ n ω
    · exact Or.inr ⟨_, ⟨(A.zeroIndex_spec h).1, hle⟩, (A.zeroIndex_spec h).2⟩
    · exact Or.inl h
  · rintro (h | ⟨j, ⟨hj, hjk⟩, hlt⟩)
    · rw [A.zeroIndex_of_not_hit h]
      exact Nat.zero_le k
    · exact (A.zeroIndex_le_of_hit hj hlt).trans hjk

/-! ## Measurability from finite index events -/

theorem measurable_markedDeadSum (n k : ℕ) (hf : Measurable f) :
    Measurable (fun ω => A.markedDeadSum n ω k f) :=
  Finset.measurable_fun_sum _ fun i _ =>
    (hf.comp (A.measurable_deleted n (i+1))).const_mul _

theorem measurable_zeroGap (hf : Measurable f) (δ : ℝ) (n k : ℕ) :
    Measurable (fun ω => A.zeroGap f δ n ω k) :=
  (((Finset.measurable_fun_sum _ fun i _ =>
    hf.comp ((measurable_pi_apply i).comp (A.measurable_live n k))).div_const _).const_mul _).sub
    ((A.measurable_markedDeadSum n k hf).const_mul δ)

theorem measurableSet_zeroGap_neg (hf : Measurable f) (δ : ℝ) (n k : ℕ) :
    MeasurableSet {ω | A.zeroGap f δ n ω k < 0} :=
  measurableSet_lt (A.measurable_zeroGap hf δ n k) measurable_const

/-- The hit event is measurable for every measurable mark and every real tolerance. -/
theorem measurableSet_zeroHit (hf : Measurable f) (δ : ℝ) (n : ℕ) :
    MeasurableSet {ω | A.zeroHit f δ n ω} := by
  have he : {ω | A.zeroHit f δ n ω} = ⋃ k : ℕ, {ω | 1 ≤ k ∧ A.zeroGap f δ n ω k < 0} := by
    ext ω
    simp only [zeroHit, mem_ofPred_eq, mem_iUnion]
  rw [he]
  exact MeasurableSet.iUnion fun k =>
    (MeasurableSet.const _).inter (A.measurableSet_zeroGap_neg hf δ n k)

/-- The first strict hit with its fallback is a measurable index for every
measurable mark and every real tolerance. No hit is assumed on any stream. -/
theorem measurable_zeroIndex (hf : Measurable f) (δ : ℝ) (n : ℕ) :
    Measurable (fun ω => A.zeroIndex f δ n ω) := by
  apply measurable_of_Iic
  intro k
  have he : (fun ω => A.zeroIndex f δ n ω) ⁻¹' Iic k = {ω | A.zeroHit f δ n ω}ᶜ ∪
      ⋃ j ∈ Icc 1 k, {ω | A.zeroGap f δ n ω j < 0} := by
    ext ω
    simp only [mem_preimage, mem_Iic, A.zeroIndex_le_iff, mem_union, mem_compl_iff,
      mem_ofPred_eq, mem_iUnion, exists_prop]
  rw [he]
  exact (A.measurableSet_zeroHit hf δ n).compl.union
    (MeasurableSet.biUnion (Set.to_countable _) fun j _ => A.measurableSet_zeroGap_neg hf δ n j)

/-! ## The likelihood mark is the evidence stop -/

theorem zeroGap_likelihood (δ : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    A.zeroGap M.likelihood δ n ω k = A.gap n ω δ k := rfl

theorem zeroHit_likelihood_iff (δ : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    A.zeroHit M.likelihood δ n ω ↔ A.hitExists n ω δ :=
  exists_congr fun k => and_congr_right fun _ => by
    rw [A.zeroGap_likelihood, gap, sub_neg]

theorem zeroIndex_likelihood (δ : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    A.zeroIndex M.likelihood δ n ω = A.hitIndex n ω δ := by
  by_cases h : A.zeroHit M.likelihood δ n ω
  · have h' := (A.zeroHit_likelihood_iff δ n ω).mp h
    obtain ⟨h1, h2⟩ := A.zeroIndex_spec h
    obtain ⟨h3, h4⟩ := A.hitIndex_spec h'
    rw [A.zeroGap_likelihood, gap, sub_neg] at h2
    refine le_antisymm (A.zeroIndex_le_of_hit h3 ?_) (A.hitIndex_le_of_hit h1 h2)
    rw [A.zeroGap_likelihood, gap, sub_neg]
    exact h4
  · rw [A.zeroIndex_of_not_hit h,
      A.hitIndex_of_not_exists fun h' => h ((A.zeroHit_likelihood_iff δ n ω).mpr h')]

end ParticleReview.AdaptiveRule
