module

public import ParticleMenuTargetLaw
public import ParticleMenuIndex

/-! # A deterministic deadline for the native sampler

Search the completed events up to time H for the first strictly negative
post-replacement gap. On a miss report the cloud and totals at the deadline
itself. A hit at the last event is a success. For H beyond the fluid crossing
the probability of a miss decays faster than any inverse population power.
The capped and uncapped reports have the same Gaussian limits. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling Set
namespace ParticleReview.Menu.Lift
variable {d : ℕ} {E : Type*} [MeasurableSpace E] {ι : Type} [MeasurableSpace ι]
  {M : Model d} {π : Measure E} {z L u : E → ℝ} {K : ι → Fin M.T → Kernel E E}
  (D : Lift M π z K) (C : Selector E ι) {n : ℕ} {δ H t B U : ℝ}

/-- The gap is nonnegative at every completed event up to the deadline. -/
def deadlineMiss (L : E → ℝ) (δ H : ℝ) (n : ℕ) (ζ : TargetNoise M E n) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ completed n H → 0 ≤ D.targetGap C L δ n ζ k

/-- A finite search with forced reporting at the deadline on a miss. -/
def deadlineIndex (L : E → ℝ) (δ H : ℝ) (n : ℕ) (ζ : TargetNoise M E n) : ℕ :=
  let J := (Finset.Icc 1 (completed n H)).filter (fun k => D.targetGap C L δ n ζ k < 0)
  if h : J.Nonempty then J.min' h else completed n H

theorem deadlineMiss_iff (ζ : TargetNoise M E n) :
    D.deadlineMiss C L δ H n ζ ↔
      ¬ (1 ≤ D.targetIndex C L δ n ζ ∧ D.targetIndex C L δ n ζ ≤ completed n H) := by
  constructor
  · rintro h ⟨hk,hle⟩
    exact (D.targetIndex_spec C ((D.targetIndex_pos_iff C).mp hk)).2.not_ge (h _ hk hle)
  · intro h k hk hle
    apply le_of_not_gt
    intro hneg
    exact h ⟨(D.targetIndex_spec C ⟨k,hk,hneg⟩).1, (D.targetIndex_le_of_hit C hk hneg).trans hle⟩

/-- The finite search agrees with the uncapped index whenever
a strict hit occurs in the search range. -/
theorem deadlineIndex_eq (ζ : TargetNoise M E n) :
    D.deadlineIndex C L δ H n ζ =
      if 1 ≤ D.targetIndex C L δ n ζ ∧ D.targetIndex C L δ n ζ ≤ completed n H then
        D.targetIndex C L δ n ζ else completed n H := by
  let J := (Finset.Icc 1 (completed n H)).filter (fun k => D.targetGap C L δ n ζ k < 0)
  change (if h : J.Nonempty then J.min' h else completed n H) = _
  split
  · rename_i h
    obtain ⟨hk,hneg⟩ := Finset.mem_filter.mp (J.min'_mem h)
    obtain ⟨hk1,hkH⟩ := Finset.mem_Icc.mp hk
    have hle := D.targetIndex_le_of_hit C hk1 hneg
    obtain ⟨hi,hg⟩ := D.targetIndex_spec C ⟨_,hk1,hneg⟩
    have hiH := hle.trans hkH
    rw [ite_eq_left ⟨hi,hiH⟩]
    exact le_antisymm (J.min'_le _ (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hi,hiH⟩,hg⟩)) hle
  · rename_i h
    symm
    apply ite_eq_right
    rintro ⟨hi,hiH⟩
    exact h ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi,hiH⟩,
      (D.targetIndex_spec C ((D.targetIndex_pos_iff C).mp hi)).2⟩⟩

theorem deadlineIndex_le (ζ : TargetNoise M E n) :
    D.deadlineIndex C L δ H n ζ ≤ completed n H := by
  rw [D.deadlineIndex_eq C]
  split
  · exact And.right (by assumption)
  · exact le_rfl

theorem deadlineIndex_of_miss {ζ : TargetNoise M E n} (h : D.deadlineMiss C L δ H n ζ) :
    D.deadlineIndex C L δ H n ζ = completed n H := by
  rw [D.deadlineIndex_eq C, ite_eq_right ((D.deadlineMiss_iff C ζ).mp h)]

theorem deadlineIndex_of_hit {ζ : TargetNoise M E n} (h : ¬ D.deadlineMiss C L δ H n ζ) :
    D.deadlineIndex C L δ H n ζ = D.targetIndex C L δ n ζ := by
  rw [D.deadlineMiss_iff C, not_not] at h
  rw [D.deadlineIndex_eq C, ite_eq_left h]

section General
variable [D.Joint]

theorem measurableSet_deadlineMiss (hL : Measurable L) (δ H : ℝ) (n : ℕ) :
    MeasurableSet {ζ | D.deadlineMiss C L δ H n ζ} := by
  simp_rw [D.deadlineMiss_iff C]
  have hm := D.measurable_targetIndex C hL δ n
  exact ((measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)).compl

theorem measurable_deadlineIndex (hL : Measurable L) (δ H : ℝ) (n : ℕ) :
    Measurable (D.deadlineIndex C L δ H n) := by
  have hm := D.measurable_targetIndex C hL δ n
  rw [funext (D.deadlineIndex_eq C (L := L) (δ := δ) (H := H) (n := n))]
  exact Measurable.ite ((measurableSet_le measurable_const hm).inter
    (measurableSet_le hm measurable_const)) hm measurable_const

variable [D.Stable] [D.Controlled] [MeasurableEq E]

section Deadline
variable (hL : Measurable L) (h0 : ∀ y, 0 ≤ L y) (hb : ∀ y, |L y| ≤ B)
    (hδ : 0 < δ) (ht : 0 < t) (heq : zeroGapCentre M (L ∘ D.encode) δ t = 0)
    (hl : ∀ s, 0 ≤ s → s < t → 0 < zeroGapCentre M (L ∘ D.encode) δ s)
    (hr : ∀ s, t < s → zeroGapCentre M (L ∘ D.encode) δ s < 0) (htH : t < H)
include hL h0 hb hδ ht heq hl hr htH

/-- The missed search probability is smaller than every fixed inverse
power of the population. This requires no limiting choice of menu entry. -/
theorem deadline_miss_rate (p : ℕ) :
    Tendsto (fun n => population n ^ p * (targetLaw M π n).real
      {ζ | D.deadlineMiss C L δ H n ζ}) atTop (𝓝 0) := by
  have h := (D.rule C).menuZeroDeadline_miss_rate (D.rule_recordCut_moments C H (ht.trans htH).le)
    (hL.comp D.measurable_encode) (fun x => h0 (D.encode x)) (fun x => hb (D.encode x))
    hδ ht heq hl hr htH p
  refine h.congr fun n => congrArg (population n ^ p * ·) (congrArg ENNReal.toReal ?_)
  refine D.transfer_measure C (D.measurableSet_deadlineMiss C hL δ H n) ?_
  intro ω hω
  simp only [mem_ofPred_eq, deadlineMiss, hω.gap, AdaptiveRule.zeroDeadline_eq_zero_iff]

/-- The forced index can differ from the uncapped one only on a miss. -/
theorem deadlineIndex_ne_rate (p : ℕ) :
    Tendsto (fun n => population n ^ p * (targetLaw M π n).real
      {ζ | D.deadlineIndex C L δ H n ζ ≠ D.targetIndex C L δ n ζ}) atTop (𝓝 0) := by
  have : IsProbabilityMeasure π := by
    rw [← D.map_prior]
    exact (Measure.isProbabilityMeasure_map_iff D.measurable_encode.aemeasurable).mpr inferInstance
  refine squeeze_zero (fun n => mul_nonneg (by unfold population; positivity) measureReal_nonneg)
    ?_ (D.deadline_miss_rate C hL h0 hb hδ ht heq hl hr htH p)
  intro n
  refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by unfold population; positivity)
  intro ζ hζ
  by_contra h
  exact hζ (D.deadlineIndex_of_hit C h)

theorem deadline_miss_prob :
    Tendsto (fun n => targetLaw M π n {ζ | D.deadlineMiss C L δ H n ζ}) atTop (𝓝 0) := by
  have : IsProbabilityMeasure π := by
    rw [← D.map_prior]
    exact (Measure.isProbabilityMeasure_map_iff D.measurable_encode.aemeasurable).mpr inferInstance
  simpa [ofReal_measureReal] using ENNReal.tendsto_ofReal
    (D.deadline_miss_rate C hL h0 hb hδ ht heq hl hr htH 0)

/-- Consistency holds even though the forced report uses the final live
cloud on every stream whose gap stayed nonnegative. -/
theorem deadlineIndex_lln (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => targetLaw M π n
      {ζ | ε ≤ |(D.deadlineIndex C L δ H n ζ : ℝ) / population n - t|}) atTop (𝓝 0) := by
  have h := (D.deadline_miss_prob C hL h0 hb hδ ht heq hl hr htH).add
    (D.targetIndex_lln C hL h0 hb hδ ht heq hl hr ε hε)
  rw [zero_add] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le) (fun n => le_trans (measure_mono ?_) (measure_union_le _ _))
  intro ζ hζ
  by_cases hh : D.deadlineMiss C L δ H n ζ
  · exact Or.inl hh
  right
  simpa only [mem_ofPred_eq, D.deadlineIndex_of_hit C hh] using hζ

end Deadline

end General

section Limits
variable [Fintype ι] [MeasurableSingletonClass ι] [Nonempty ι] [MeasurableEq E]
variable [IsProbabilityMeasure π] {i : ℝ → ι} (hi : Measurable i) (hg : GridStable i)
    (hL : Measurable L) (h0 : ∀ y, 0 ≤ L y) (hb : ∀ y, |L y| ≤ B)
    (hδ : 0 < δ) (ht : 0 < t) (heq : zeroGapCentre M (L ∘ D.encode) δ t = 0)
    (hl : ∀ s, 0 ≤ s → s < t → 0 < zeroGapCentre M (L ∘ D.encode) δ s)
    (hr : ∀ s, t < s → zeroGapCentre M (L ∘ D.encode) δ s < 0)
include hi hg hL h0 hb hδ ht heq hl hr

/-- One variance for each bounded signed mark, shared across selectors,
the uncapped index and every fixed deadline beyond the crossing. -/
theorem deadline_total_limit (hu : Measurable u) (bu : ∀ y, |u y| ≤ U) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ C : Selector E ι, D.Chooses C i →
      TendstoInDistribution (fun n ζ => Real.sqrt (population n) *
        (D.targetTotal C n ζ (D.targetIndex C L δ n ζ) u - ∫ y, u y ∂π))
        atTop id (targetLaw M π) (gaussianReal 0 V.toNNReal) ∧
      ∀ H : ℝ, t < H →
      TendstoInDistribution (fun n ζ => Real.sqrt (population n) *
        (D.targetTotal C n ζ (D.deadlineIndex C L δ H n ζ) u - ∫ y, u y ∂π))
        atTop id (targetLaw M π) (gaussianReal 0 V.toNNReal) := by
  obtain ⟨V,hV,both⟩ := D.total_limit hi hg ht.le hu bu
  refine ⟨V,hV,fun C hC => ⟨?_,fun H htH => ?_⟩⟩
  · exact both C hC (D.targetIndex C L δ) (D.measurable_targetIndex C hL δ)
      (D.targetIndex_lln C hL h0 hb hδ ht heq hl hr)
  · exact both C hC (D.deadlineIndex C L δ H) (D.measurable_deadlineIndex C hL δ H)
      (D.deadlineIndex_lln C hL h0 hb hδ ht heq hl hr htH)

/-- For the posterior ratio the same Gaussian law holds with or without
the deadline, using the target likelihood as the stopping mark. -/
theorem deadline_posterior_limit (hm : 0 < ∫ y, L y ∂π)
    (hu : Measurable u) (bu : ∀ y, |u y| ≤ U) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ C : Selector E ι, D.Chooses C i →
      TendstoInDistribution (fun n ζ => Real.sqrt (population n) *
        (D.targetPosterior C L u n ζ (D.targetIndex C L δ n ζ) -
          (∫ y, L y * u y ∂π) / (∫ y, L y ∂π)))
        atTop id (targetLaw M π) (gaussianReal 0 V.toNNReal) ∧
      ∀ H : ℝ, t < H →
      TendstoInDistribution (fun n ζ => Real.sqrt (population n) *
        (D.targetPosterior C L u n ζ (D.deadlineIndex C L δ H n ζ) -
          (∫ y, L y * u y ∂π) / (∫ y, L y ∂π)))
        atTop id (targetLaw M π) (gaussianReal 0 V.toNNReal) := by
  obtain ⟨V,hV,both⟩ := D.posterior_limit hi hg ht.le hL hb hm hu bu
  refine ⟨V,hV,fun C hC => ⟨?_,fun H htH => ?_⟩⟩
  · exact both C hC (D.targetIndex C L δ) (D.measurable_targetIndex C hL δ)
      (D.targetIndex_lln C hL h0 hb hδ ht heq hl hr)
  · exact both C hC (D.deadlineIndex C L δ H) (D.measurable_deadlineIndex C hL δ H)
      (D.deadlineIndex_lln C hL h0 hb hδ ht heq hl hr htH)

end Limits

end ParticleReview.Menu.Lift
