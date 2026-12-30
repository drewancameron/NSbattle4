module

public import ParticleAdaptiveZeroSupport
public import ParticleAdaptiveZeroMoments
public import ParticleAdaptiveZeroPosterior

/-! # Adaptive reports with zeros, starting from the entire prior

The sampler uses a randomized upper rank on the original prior, including
the entire zero plateau. Fit the raw covariance on the auxiliary plane.
No pilot or conditioning is used. The mathematical index is zero on a miss,
so the completed total then equals the initial live mean. This convention
defines a random variable and does not detect nontermination online. -/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace ParticleReview.Conull
variable {d m : ℕ} {M : Model d} {κ δ : ℝ} {E : Type*} [MeasurableSpace E]
  {π : Measure E} [IsProbabilityMeasure π] {L : E → ℝ}
  {e : Point d → E × ℝ} {G : Set (Point d)}

/-- Full-prior, uncapped first-hit inference. The index on a miss is part
of the definition. Every bounded signed mark can be reported at this index.
Taking the likelihood as mark gives the evidence on the original scale. -/
structure FullPriorStop (M : Model d) (π : Measure E) (L : E → ℝ) (p : Point d → E)
    (κ δ t : ℝ) : Prop where
  positive : 0 < t
  crossing : zeroGapCentre M (L ∘ p) δ t = 0
  before : ∀ s, 0 ≤ s → s < t → 0 < zeroGapCentre M (L ∘ p) δ s
  after : ∀ s, t < s → zeroGapCentre M (L ∘ p) δ s < 0
  first : ∀ A : AdaptiveRule M, (∀ n, Measurable (A.zeroIndex (L ∘ p) δ n)) ∧
    ∀ n ω, let k := A.zeroIndex (L ∘ p) δ n ω
           (k = 0 ↔ ¬ A.zeroHit (L ∘ p) δ n ω) ∧
           (A.zeroHit (L ∘ p) δ n ω → 1 ≤ k ∧ A.zeroGap (L ∘ p) δ n ω k < 0) ∧
           ∀ j, 1 ≤ j → j < k → 0 ≤ A.zeroGap (L ∘ p) δ n ω j
  miss : ∀ A : AdaptiveRule M, A = rawRule M κ ∨ A = rawOracleRule M κ →
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ¬ A.zeroHit (L ∘ p) δ n ω}) atTop (𝓝 0)
  consistent : ∀ A : AdaptiveRule M, A = rawRule M κ ∨ A = rawOracleRule M κ →
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |(A.zeroIndex (L ∘ p) δ n ω : ℝ) / population n - t|}) atTop (𝓝 0)
  total : ∀ {u : E → ℝ}, Measurable u → (∃ C : ℝ, ∀ y, |u y| ≤ C) →
    ∃ V : ℝ, 0 ≤ V ∧ ∀ A : AdaptiveRule M, A = rawRule M κ ∨ A = rawOracleRule M κ →
      let Y := A.zeroObserved (L ∘ p) δ (u ∘ p)
      (∀ n, Measurable (Y n)) ∧
      TendstoInDistribution (fun n ω => Real.sqrt (population n) * (Y n ω - ∫ y, u y ∂π))
        atTop id (runLaw M.toSamplerData) (gaussianReal 0 V.toNNReal) ∧
      Tendsto (fun n => Real.sqrt (population n) *
        ((∫ ω, Y n ω ∂runLaw M.toSamplerData n) - ∫ y, u y ∂π)) atTop (𝓝 0) ∧
      Tendsto (fun n => population n * variance (Y n) (runLaw M.toSamplerData n)) atTop (𝓝 V)
  posterior : ∀ {u : E → ℝ}, Measurable u → (∃ C : ℝ, ∀ y, |u y| ≤ C) →
    ∃ V : ℝ, 0 ≤ V ∧ ∀ A : AdaptiveRule M, A = rawRule M κ ∨ A = rawOracleRule M κ →
      TendstoInDistribution (fun n ω => Real.sqrt (population n) *
        (A.zeroPosterior (L ∘ p) (u ∘ p) n ω (A.zeroIndex (L ∘ p) δ n ω) -
          (∫ y, L y * u y ∂π) / (∫ y, L y ∂π)))
        atTop id (runLaw M.toSamplerData) (gaussianReal 0 V.toNNReal)

theorem RandomEncoding.fullPriorStop (h : RandomEncoding M π L e G)
    (h0 : ∀ y, 0 ≤ L y) (hb : ∃ B : ℝ, ∀ y, |L y| ≤ B)
    (hm : 0 < (π {y | 0 < L y}).toReal) (hκ : 0 < κ) (hδ : 0 < δ) :
    ∃ t, FullPriorStop M π L (fun x => (e x).1) κ δ t := by
  obtain ⟨B,hb⟩ := hb
  let p := fun x => (e x).1
  let f := L ∘ p
  have hf : Measurable f := h.measurable_score.comp h.measurable_state
  have hz : ∀ x, 0 ≤ f x := fun x => h0 (p x)
  have bf : ∀ x, |f x| ≤ B := fun x => hb (p x)
  have ha : (π {y | 0 < L y}).toReal ≤ 1 := measureReal_le_one
  have hs := h.positive_iff_mass h0
  have hmean := zeroGap_mean_pos M hf hz bf hm ha hs
  obtain ⟨t,ht,heq,hl,hr⟩ := zeroGap_crossing M hf hz bf hm ha hs hδ
  refine ⟨t,ht,heq,hl,hr,?_,fun A hA => A.zeroMiss_prob hκ hA hf hz bf hδ ht heq hl hr,
    fun A hA => A.zeroIndex_lln hκ hA hf hz bf hδ ht heq hl hr,?_,?_⟩
  · intro A
    exact ⟨A.measurable_zeroIndex hf δ,fun _ _ => ⟨A.zeroIndex_eq_zero_iff,A.zeroIndex_spec,
      fun _ hj hh => A.zeroGap_nonneg_of_lt_zeroIndex hj hh⟩⟩
  · rintro u hu ⟨C,bu⟩
    have hc : Measurable (u ∘ p) := hu.comp h.measurable_state
    have bc : ∀ x, |(u ∘ p) x| ≤ C := fun x => bu (p x)
    obtain ⟨V,hV,both⟩ := adaptiveBorelTotalCLT M hκ ht.le hc bc
    refine ⟨V,hV,?_⟩
    intro A hA Y
    have hclt := both A hA (A.zeroIndex f δ) (A.measurable_zeroIndex hf δ)
      (A.zeroIndex_lln hκ hA hf hz bf hδ ht heq hl hr)
    rw [← h.integral_comp hu]
    exact ⟨A.measurable_zeroObserved hf δ hc,hclt,
      A.zero_bias_variance hκ hA hf hz bf hδ ht heq hl hr hc bc hV hclt⟩
  · rintro u hu ⟨C,bu⟩
    obtain ⟨V,hV,both⟩ := adaptiveZeroPosteriorCLT M hκ ht.le hf bf hmean
      (hu.comp h.measurable_state) (fun x => bu (p x))
    rw [← h.integral_comp (f := fun y => L y * u y) (h.measurable_score.mul hu),
      ← h.integral_comp h.measurable_score]
    exact ⟨V,hV,fun A hA => both A hA (A.zeroIndex f δ) (A.measurable_zeroIndex hf δ)
      (A.zeroIndex_lln hκ hA hf hz bf hδ ht heq hl hr)⟩

/-- One auxiliary representation for the full prior and all fixed positive
scales and tolerances, even with atoms at zero or at the maximum. -/
theorem adaptiveFullPriorCLT [StandardBorelSpace E] (π : Measure E) [IsProbabilityMeasure π]
    (hL : Measurable L) (h0 : ∀ y, 0 ≤ L y) (hb : ∃ B : ℝ, ∀ y, |L y| ≤ B)
    (hm : 0 < (π {y | 0 < L y}).toReal) (ht : 0 < m) :
    ∃ (e : Point 2 → E × ℝ) (G : Set (Point 2)),
      RandomEncoding (Plateau.witness m ht) π L e G ∧
      ∀ {κ δ : ℝ}, 0 < κ → 0 < δ →
        ∃ t, FullPriorStop (Plateau.witness m ht) π L (fun x => (e x).1) κ δ t := by
  obtain ⟨e,G,h⟩ := exists_randomEncoding π hL ht
  exact ⟨e,G,h,h.fullPriorStop h0 hb hm⟩

end ParticleReview.Conull
