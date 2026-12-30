module

public import ParticleSliceLocal
public import ParticleLocationStops

/-! # Stopped reports from uniform control of completed totals

Uniform control of every bounded completed total through each fixed
horizon passes to the first strict hit and to finite deadlines that are
eventually past the crossing by a fixed margin. The posterior ratio uses
continuity of real division at a positive denominator. A miss is charged
to the supplied bound for the fixed deadline. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Topology
namespace ParticleReview.Growing
open Pool Location

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {z L u : X → ℝ} {F : ℝ → X → Ω → X} {δ t : ℝ}

/-- Every bounded measurable completed total stays within any fixed accuracy
of its prior integral at all indices through a fixed horizon, except on
events smaller than every inverse population power. -/
def SectionTotals (π : Measure X) [IsProbabilityMeasure π] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (z : X → ℝ) (F : ℝ → X → Ω → X) : Prop :=
  ∀ {u : X → ℝ}, Measurable u → (∃ U : ℝ, ∀ x, |u x| ≤ U) → ∀ {H ε : ℝ}, 0 ≤ H → 0 < ε →
    Slice.Small π μ z F (fun n => {P | ∃ j ≤ completed n H,
      ε ≤ |History.total z u n j P - ∫ x, u x ∂π|})

private theorem small_of_eventually {E A : ∀ n, Set (History X n)}
    (ha : Slice.Small π μ z F A) (hs : ∀ᶠ n in atTop, E n ⊆ A n) :
    Slice.Small π μ z F E := by
  intro p
  refine squeeze_zero' (Eventually.of_forall fun _ => mul_nonneg
    (by unfold population; positivity) measureReal_nonneg) (hs.mono fun n hn => ?_) (ha p)
  exact mul_le_mul_of_nonneg_left (measureReal_mono (Set.preimage_mono hn))
    (by unfold population; positivity)

private theorem ratio_close {A D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) :
    ∃ η > 0, ∀ a d : ℝ, |a - A| < η → |d - D| < η → d ≠ 0 ∧ |a / d - A / D| < ε := by
  have hc : ContinuousAt (fun p : ℝ × ℝ => p.1 / p.2) (A, D) :=
    continuousAt_fst.div continuousAt_snd hD.ne'
  obtain ⟨η, hη, h⟩ := Metric.continuousAt_iff.mp hc ε hε
  refine ⟨min η D, lt_min hη hD, fun a d ha hd => ⟨?_, ?_⟩⟩
  · intro h0
    rw [h0, zero_sub, abs_neg, abs_of_pos hD] at hd
    exact lt_irrefl _ (hd.trans_le (min_le_right _ _))
  · have hh := h (x := (a, d)) (by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt (ha.trans_le (min_le_left _ _)) (hd.trans_le (min_le_left _ _)))
    rwa [Real.dist_eq] at hh

omit [MeasurableSpace X] in
private theorem cover {n J K : ℕ} {P : History X n} {ε η a b c : ℝ} (hJ : J ≤ K)
    (hr : ∀ x d : ℝ, |x - c| < η → |d - b| < η → d ≠ 0 ∧ |x / d - c / b| < ε)
    (hP : ε ≤ |History.total z u n J P - a| ∨ ε ≤ |History.posterior z L u n J P - c / b|) :
    P ∈ {P : History X n | ∃ j ≤ K, ε ≤ |History.total z u n j P - a|} ∪
      ({P : History X n | ∃ j ≤ K, η ≤ |History.total z L n j P - b|} ∪
        {P : History X n | ∃ j ≤ K, η ≤ |History.total z (fun x => L x * u x) n j P - c|}) := by
  rcases hP with hP | hP
  · exact .inl ⟨J, hJ, hP⟩
  by_cases hd : η ≤ |History.total z L n J P - b|
  · exact .inr (.inl ⟨J, hJ, hd⟩)
  by_cases hx : η ≤ |History.total z (fun x => L x * u x) n J P - c|
  · exact .inr (.inr ⟨J, hJ, hx⟩)
  obtain ⟨h0, hlt⟩ := hr _ _ (lt_of_not_ge hx) (lt_of_not_ge hd)
  rw [History.posterior, ite_eq_right h0] at hP
  exact (hP.not_gt hlt).elim

/-- Bounded totals and posterior ratios are within any fixed accuracy of
their limits at the first strict hit and at every finite deadline eventually
past the crossing by a fixed margin, outside events smaller than every
inverse population power. -/
theorem SectionTotals.reports (h : SectionTotals π μ z F) (hL : Measurable L)
    (bL : ∃ B : ℝ, ∀ x, |L x| ≤ B) (hp : 0 < ∫ x, L x ∂π) (ht : 0 < t)
    (hm : ∀ {H}, t < H → Slice.Small π μ z F (Slice.missed z L δ H))
    (hu : Measurable u) (bu : ∃ U : ℝ, ∀ x, |u x| ≤ U) {ε : ℝ} (hε : 0 < ε) :
    let R := fun J : ∀ n, History X n → ℕ =>
      Slice.Small π μ z F (fun n => {P |
        ε ≤ |History.total z u n (J n P) P - ∫ x, u x ∂π| ∨
        ε ≤ |History.posterior z L u n (J n P) P -
          (∫ x, L x * u x ∂π) / (∫ x, L x ∂π)|})
    R (History.index z L δ) ∧
    ∀ b : ℕ → ℝ, (∃ c > t, ∀ᶠ n in atTop, c ≤ b n) →
      R (fun n => History.deadline z L δ (b n) n) := by
  obtain ⟨B, hB⟩ := bL
  obtain ⟨U, hU⟩ := bu
  have bLu : ∃ W : ℝ, ∀ x, |L x * u x| ≤ W := ⟨B * U, fun x => by
    rw [abs_mul]
    exact mul_le_mul (hB x) (hU x) (abs_nonneg _) ((abs_nonneg _).trans (hB x))⟩
  obtain ⟨η, hη, hr⟩ := ratio_close (A := ∫ x, L x * u x ∂π) hp hε
  have key (J : ∀ n, History X n → ℕ) {H : ℝ} (hH : t < H)
      (hJ : ∀ᶠ n in atTop, ∀ P : History X n, P ∉ Slice.missed z L δ H n →
        J n P ≤ completed n H) :
      Slice.Small π μ z F (fun n => {P |
        ε ≤ |History.total z u n (J n P) P - ∫ x, u x ∂π| ∨
        ε ≤ |History.posterior z L u n (J n P) P -
          (∫ x, L x * u x ∂π) / (∫ x, L x ∂π)|}) := by
    have h0 : 0 ≤ H := ht.le.trans hH.le
    refine small_of_eventually ((hm hH).union ((h hu ⟨U, hU⟩ h0 hε).union
      ((h hL ⟨B, hB⟩ h0 hη).union (h (hL.mul hu) bLu h0 hη))))
      (hJ.mono fun n hn P hP => ?_)
    by_cases hmiss : P ∈ Slice.missed z L δ H n
    · exact .inl hmiss
    · exact .inr (cover (hn P hmiss) hr hP)
  refine ⟨key _ (lt_add_one t) (Eventually.of_forall fun n P hP => ?_),
    fun b ⟨c, hc, hb⟩ => key _ hc (hb.mono fun n hn P hP => ?_)⟩
  · obtain ⟨k, hk, hkH, hg⟩ := not_not.mp hP
    refine le_trans (le_of_not_gt fun hlt => ?_) hkH
    exact ((History.first z L δ n P).2.2 k hk hlt).not_gt hg
  · obtain ⟨k, hk, hkH, hg⟩ := not_not.mp hP
    have hkb : k ≤ completed n (b n) := hkH.trans (Nat.floor_mono
      (mul_le_mul_of_nonneg_left hn (by unfold population; positivity)))
    let J := (Finset.Icc 1 (completed n (b n))).filter
      (fun j => History.gap z L δ n j P < 0)
    have hmem : k ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk, hkb⟩, hg⟩
    change (if h : J.Nonempty then J.min' h else completed n (b n)) ≤ completed n c
    rw [dite_eq_left ⟨k, hmem⟩]
    exact (J.min'_le k hmem).trans hkH

end ParticleReview.Growing
