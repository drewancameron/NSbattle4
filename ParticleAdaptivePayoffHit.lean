module

public import ParticlePayoff
public import ParticleAdaptiveMarked
import ParticleRawLiveMoments

/-! # First strict payoff hit on any adaptive row

The strict comparison of `ParticlePayoff` on the physical row of an arbitrary
`AdaptiveRule`. The dead part is the completed signed total with the exact
deletion widths. The live part uses every copy after the last replacement.
The first index `k ≥ 1` with strict inequality exists on every stream, for
every positive tolerance. Equality continues the run. No law of the row and
no consistency statement enters here.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set NestedSampling
open scoped Topology
namespace ParticleReview
namespace PositivePayoff
variable {d : ℕ} {M : Model d} (g : PositivePayoff d) (A : AdaptiveRule M)

/-- The remaining weight times the live mean after `k` replacements. -/
def adaptiveLive (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) : ℝ :=
  remainingWeight n k * A.liveMean n ω k g.value

theorem adaptiveLive_add_dead (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    A.markedDeadSum n ω k g.value + g.adaptiveLive A n ω k = A.markedTotal n ω k g.value := rfl

theorem adaptiveDead_succ_pos (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    0 < eventWeight n (k+1) * g.value (A.deleted n ω (k+1)) :=
  mul_pos (eventWeight_succ_pos n k) (g.pos _)

theorem adaptiveDead_monotone (n : ℕ) (ω : Noise M.toSamplerData n) :
    Monotone fun k => A.markedDeadSum n ω k g.value :=
  monotone_nat_of_le_succ fun k => by
    simp only [AdaptiveRule.markedDeadSum]
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (g.adaptiveDead_succ_pos A n ω k).le

theorem adaptiveDead_pos (n : ℕ) (ω : Noise M.toSamplerData n) {k : ℕ} (hk : 1 ≤ k) :
    0 < A.markedDeadSum n ω k g.value := by
  have h1 : 0 < A.markedDeadSum n ω 1 g.value := by
    simpa [AdaptiveRule.markedDeadSum] using g.adaptiveDead_succ_pos A n ω 0
  exact h1.trans_le (g.adaptiveDead_monotone A n ω hk)

theorem adaptiveLive_le (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    g.adaptiveLive A n ω k ≤ remainingWeight n k * g.bound :=
  mul_le_mul_of_nonneg_left ((le_abs_self _).trans (A.abs_liveMean_le n ω k g.bounded))
    (show 0 ≤ remainingWeight n k from (Real.exp_pos _).le)

/-- A strict hit after at least one replacement occurs on every stream. -/
theorem adaptive_stop_exists {δ : ℝ} (hδ : 0 < δ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    ∃ k : ℕ, 1 ≤ k ∧ g.adaptiveLive A n ω k < δ * A.markedDeadSum n ω k g.value := by
  have h1 : 0 < A.markedDeadSum n ω 1 g.value := g.adaptiveDead_pos A n ω le_rfl
  have hpos := div_pos (mul_pos hδ h1) g.bound_pos
  obtain ⟨j,hj⟩ := exists_nat_gt
    (-(Real.log (δ * A.markedDeadSum n ω 1 g.value / g.bound) * (n+2:ℝ)))
  have hw : remainingWeight n (j+1) < δ * A.markedDeadSum n ω 1 g.value / g.bound := by
    unfold remainingWeight
    conv_rhs => rw [← Real.exp_log hpos]
    apply Real.exp_lt_exp.mpr
    apply (div_lt_iff₀ (by positivity : 0 < (n+2:ℝ))).mpr
    push_cast
    linarith
  refine ⟨j+1,by omega,?_⟩
  exact (g.adaptiveLive_le A n ω (j+1)).trans_lt
    (((lt_div_iff₀ g.bound_pos).mp hw).trans_le
      (mul_le_mul_of_nonneg_left (g.adaptiveDead_monotone A n ω (show 1 ≤ j+1 by omega)) hδ.le))

/-- The first index `k ≥ 1` at which the live remainder is strictly below
`δ` times the completed dead total. -/
def adaptiveIndex {δ : ℝ} (hδ : 0 < δ) (n : ℕ) (ω : Noise M.toSamplerData n) : ℕ := by
  classical
  exact Nat.find (g.adaptive_stop_exists A hδ n ω)

theorem adaptiveIndex_spec {δ : ℝ} (hδ : 0 < δ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    1 ≤ g.adaptiveIndex A hδ n ω ∧
      g.adaptiveLive A n ω (g.adaptiveIndex A hδ n ω) <
        δ * A.markedDeadSum n ω (g.adaptiveIndex A hδ n ω) g.value := by
  classical
  exact Nat.find_spec (g.adaptive_stop_exists A hδ n ω)

theorem adaptiveIndex_le_iff {δ : ℝ} (hδ : 0 < δ) (n : ℕ) (ω : Noise M.toSamplerData n)
    (k : ℕ) :
    g.adaptiveIndex A hδ n ω ≤ k ↔
      ∃ j ∈ Icc 1 k, g.adaptiveLive A n ω j < δ * A.markedDeadSum n ω j g.value := by
  classical
  constructor
  · intro h
    exact ⟨_,⟨(g.adaptiveIndex_spec A hδ n ω).1,h⟩,(g.adaptiveIndex_spec A hδ n ω).2⟩
  · rintro ⟨j,⟨hj,hjk⟩,hlt⟩
    exact (Nat.find_min' (g.adaptive_stop_exists A hδ n ω) (m := j) ⟨hj,hlt⟩).trans hjk

/-- Before the first hit the comparison fails, with equality allowed. -/
theorem adaptiveIndex_not_lt {δ : ℝ} (hδ : 0 < δ) (n : ℕ) (ω : Noise M.toSamplerData n)
    {j : ℕ} (hj : 1 ≤ j) (hlt : j < g.adaptiveIndex A hδ n ω) :
    δ * A.markedDeadSum n ω j g.value ≤ g.adaptiveLive A n ω j := by
  by_contra h
  exact (Nat.not_le.mpr hlt)
    ((g.adaptiveIndex_le_iff A hδ n ω j).mpr ⟨j,⟨hj,le_rfl⟩,not_le.mp h⟩)

theorem measurable_adaptiveDead (n k : ℕ) :
    Measurable (fun ω => A.markedDeadSum n ω k g.value) := by
  unfold AdaptiveRule.markedDeadSum
  exact Finset.measurable_fun_sum _ fun i _ =>
    (g.measurable.comp (A.measurable_deleted n (i+1))).const_mul _

theorem measurable_adaptiveLive (n k : ℕ) : Measurable (fun ω => g.adaptiveLive A n ω k) :=
  (A.measurable_liveMean n k g.measurable).const_mul (remainingWeight n k)

theorem measurable_adaptiveIndex {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    Measurable (g.adaptiveIndex A hδ n) := by
  apply measurable_of_Iic
  intro k
  have he : (g.adaptiveIndex A hδ n) ⁻¹' Iic k =
      ⋃ j ∈ Icc 1 k, {ω | g.adaptiveLive A n ω j < δ * A.markedDeadSum n ω j g.value} := by
    ext ω
    simp only [mem_preimage,mem_Iic,g.adaptiveIndex_le_iff,mem_iUnion,mem_ofPred_eq,exists_prop]
  rw [he]
  apply MeasurableSet.biUnion (Set.to_countable _)
  intro j _
  exact measurableSet_lt (g.measurable_adaptiveLive A n j)
    ((g.measurable_adaptiveDead A n j).const_mul δ)

end PositivePayoff
end ParticleReview
