module

public import ParticleMenuIndex
public import ParticleMenuStoppedRatio
public import ParticleMenuTargetLaw

/-! # Inference at the native first strict hit

The crossing depends only on the target prior, rank, likelihood and
tolerance. Consistency holds for every predictable selector. The Gaussian
laws compare selectors tracking one measurable oracle. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set NestedSampling
open scoped Topology
namespace ParticleReview.Menu.Lift
variable {d : ℕ} {M : Model d} {E : Type*} [MeasurableSpace E]
    {ι : Type} [MeasurableSpace ι]
    {π : Measure E} [IsProbabilityMeasure π] {z L : E → ℝ} {K : ι → Fin M.T → Kernel E E}
    (D : Lift M π z K) {i : ℝ → ι} {B a δ t : ℝ}

/-- The total at a miss is the initial mean. A posterior with denominator
zero is defined to be zero. The eligibility predicate Q determines which
selectors share the Gaussian variance. Its default uses agreement with
the clock i in the finite menu. When supplied explicitly, Q encodes the
comparison to i, as in the continuous mixture's TracksWeight condition. -/
structure Stopped (L : E → ℝ) (i : ℝ → ι) (δ t : ℝ)
    (Q : Selector E ι → Prop := fun C => D.Chooses C i) : Prop where
  positive : 0 < t
  crossing : gapCentre π z L δ t = 0
  before : ∀ s, 0 ≤ s → s < t → 0 < gapCentre π z L δ s
  after : ∀ s, t < s → gapCentre π z L δ s < 0
  first : ∀ C : Selector E ι, (∀ n, Measurable (D.targetIndex C L δ n)) ∧
    ∀ n ζ, let k := D.targetIndex C L δ n ζ
           (k = 0 ↔ ¬ D.targetHit C L δ n ζ) ∧
           (D.targetHit C L δ n ζ → 1 ≤ k ∧ D.targetGap C L δ n ζ k < 0) ∧
           ∀ j, 1 ≤ j → j < k → 0 ≤ D.targetGap C L δ n ζ j
  miss : ∀ C, Tendsto (fun n => targetLaw M π n {ζ | ¬ D.targetHit C L δ n ζ}) atTop (𝓝 0)
  consistent : ∀ C, ∀ ε : ℝ, 0 < ε → Tendsto (fun n => targetLaw M π n
    {ζ | ε ≤ |(D.targetIndex C L δ n ζ : ℝ) / population n - t|}) atTop (𝓝 0)
  total : ∀ {u : E → ℝ}, Measurable u → (∃ U : ℝ, ∀ y, |u y| ≤ U) →
    ∃ V : ℝ, 0 ≤ V ∧ ∀ C, Q C →
      let Y := fun n ζ => D.targetTotal C n ζ (D.targetIndex C L δ n ζ) u
      (∀ n, Measurable (Y n)) ∧
      TendstoInDistribution (fun n ζ => Real.sqrt (population n) * (Y n ζ - ∫ y, u y ∂π))
        atTop id (targetLaw M π) (gaussianReal 0 V.toNNReal) ∧
      Tendsto (fun n => Real.sqrt (population n) *
        ((∫ ζ, Y n ζ ∂targetLaw M π n) - ∫ y, u y ∂π)) atTop (𝓝 0) ∧
      Tendsto (fun n => population n * variance (Y n) (targetLaw M π n)) atTop (𝓝 V)
  posterior : ∀ {u : E → ℝ}, Measurable u → (∃ U : ℝ, ∀ y, |u y| ≤ U) →
    ∃ V : ℝ, 0 ≤ V ∧ ∀ C, Q C →
      let Y := fun n ζ => D.targetPosterior C L u n ζ (D.targetIndex C L δ n ζ)
      (∀ n, Measurable (Y n)) ∧
      TendstoInDistribution (fun n ζ => Real.sqrt (population n) *
        (Y n ζ - (∫ y, L y * u y ∂π) / (∫ y, L y ∂π)))
        atTop id (targetLaw M π) (gaussianReal 0 V.toNNReal) ∧
      Tendsto (fun n => Real.sqrt (population n) *
        ((∫ ζ, Y n ζ ∂targetLaw M π n) - (∫ y, L y * u y ∂π) / (∫ y, L y ∂π))) atTop (𝓝 0) ∧
      Tendsto (fun n => population n * variance (Y n) (targetLaw M π n)) atTop (𝓝 V)

variable {D} in
theorem Stopped.at_crossing {Q : Selector E ι → Prop} (h : D.Stopped L i δ t Q) {s : ℝ}
    (hs : 0 ≤ s) (he : gapCentre π z L δ s = 0) : D.Stopped L i δ s Q := by
  rcases lt_trichotomy t s with hlt | rfl | hgt
  · exact ((h.after s hlt).ne he).elim
  · exact h
  · exact ((h.before s hs hgt).ne' he).elim

variable [MeasurableEq E]

theorem stopped_of_common [D.Joint] [D.Stable] [D.Controlled] {Q : Selector E ι → Prop}
    (hz : Measurable z) (hL : Measurable L)
    (h0 : ∀ y, 0 ≤ L y) (hb : ∀ y, |L y| ≤ B)
    (ha : 0 < a) (ha1 : a ≤ 1) (hs : ∀ᵐ y ∂π, 0 < L y ↔ z y < a)
    (i : ℝ → ι) (h : D.Common Q) (hδ : 0 < δ) :
    ∃ t, D.Stopped L i δ t Q := by
  obtain ⟨hm,t,ht,heq,hl,hr⟩ := D.crossing hz hL h0 hb ha ha1 hs hδ
  have hc := fun C => D.targetIndex_lln C hL h0 hb hδ ht heq hl hr
  refine ⟨t,ht,?_,?_,?_,?_,fun C => D.targetMiss_prob C hL h0 hb hδ ht heq hl hr,hc,?_,?_⟩
  · rwa [← D.gap_eq hz hL]
  · simp_rw [← D.gap_eq hz hL]
    exact hl
  · simp_rw [← D.gap_eq hz hL]
    exact hr
  · intro C
    exact ⟨D.measurable_targetIndex C hL δ,fun _ _ => ⟨D.targetIndex_eq_zero_iff C,
      D.targetIndex_spec C,fun _ hj hh => D.targetGap_nonneg_of_lt_targetIndex C hj hh⟩⟩
  · rintro u hu ⟨_,bu⟩
    exact D.stopped_total_of_common h hL h0 hb hδ ht heq hl hr hu bu
  · rintro u hu ⟨_,bu⟩
    exact D.stopped_posterior_of_common h hL h0 hb hδ ht heq hl hr hm hu bu

variable [Fintype ι] [Nonempty ι] [MeasurableSingletonClass ι]

theorem stopped (hz : Measurable z) (hL : Measurable L)
    (h0 : ∀ y, 0 ≤ L y) (hb : ∀ y, |L y| ≤ B)
    (ha : 0 < a) (ha1 : a ≤ 1) (hs : ∀ᵐ y ∂π, 0 < L y ↔ z y < a)
    (hi : Measurable i) (hg : GridStable i) (hδ : 0 < δ) :
    ∃ t, D.Stopped L i δ t :=
  D.stopped_of_common hz hL h0 hb ha ha1 hs i (D.common_of_gridStable hi hg) hδ

end ParticleReview.Menu.Lift
