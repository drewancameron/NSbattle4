module

public import ParticleAdaptiveEncode
public import ParticleAdaptiveRandomEncode
public import ParticleAdaptivePosteriorLaw
public import ParticleAdaptivePayoffMoments

/-! # Bounded positive likelihoods on a standard Borel prior

The smooth auxiliary process carries the state, ranks and genealogy.
Its raw covariance is fitted in the auxiliary coordinates. The reported
payoff, posterior contrast and evidence centre refer to the target prior.
A single representation serves every scale, tolerance and bounded mark. -/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace ParticleReview
variable {d : ℕ} {M : Model d} {κ δ : ℝ} {E : Type*} [MeasurableSpace E]

/-- The stopping rule and its law, with all ties and every completed birth.
The first two moment limits below are for signed totals. -/
structure AdaptivePriorStop (M : Model d) (π : Measure E) (L : E → ℝ) (e : Point d → E)
    (g : PositivePayoff d) (κ : ℝ) {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : Prop where
  payoff : g.value = L ∘ e
  centre : g.mean M = ∫ y, L y ∂π
  positive : 0 < t
  crossing : g.gapCentre M δ t = 0
  unique : ∀ u, 0 < u → g.gapCentre M δ u = 0 → u = t
  first : ∀ A : AdaptiveRule M, (∀ n, Measurable (g.adaptiveIndex A hδ n)) ∧
    ∀ n ω, let k := g.adaptiveIndex A hδ n ω
           1 ≤ k ∧ g.adaptiveGap A δ n ω k < 0 ∧
             ∀ j, 1 ≤ j → j < k → 0 ≤ g.adaptiveGap A δ n ω j
  consistent : ∀ A : AdaptiveRule M, A = rawRule M κ ∨ A = rawOracleRule M κ →
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |(g.adaptiveIndex A hδ n ω : ℝ) / population n - t|}) atTop (𝓝 0)
  total : ∀ {f : E → ℝ}, Measurable f → (∃ B : ℝ, ∀ y, |f y| ≤ B) →
    ∃ V : ℝ, 0 ≤ V ∧ ∀ A : AdaptiveRule M, A = rawRule M κ ∨ A = rawOracleRule M κ →
      let Y := g.adaptiveObserved A hδ (f ∘ e)
      (∀ n, Measurable (Y n)) ∧
      TendstoInDistribution (fun n ω => Real.sqrt (population n) * (Y n ω - ∫ y, f y ∂π))
        atTop id (runLaw M.toSamplerData) (gaussianReal 0 V.toNNReal) ∧
      Tendsto (fun n => Real.sqrt (population n) *
        ((∫ ω, Y n ω ∂runLaw M.toSamplerData n) - ∫ y, f y ∂π)) atTop (𝓝 0) ∧
      Tendsto (fun n => population n * variance (Y n) (runLaw M.toSamplerData n)) atTop (𝓝 V)
  posterior : ∀ {f : E → ℝ}, Measurable f → (∃ B : ℝ, ∀ y, |f y| ≤ B) →
    ∃ V : ℝ, 0 ≤ V ∧ ∀ A : AdaptiveRule M, A = rawRule M κ ∨ A = rawOracleRule M κ →
      TendstoInDistribution (fun n ω => Real.sqrt (population n) *
        (A.markedPosterior g (f ∘ e) n ω (g.adaptiveIndex A hδ n ω) -
          (∫ y, L y * f y ∂π) / (∫ y, L y ∂π)))
        atTop id (runLaw M.toSamplerData) (gaussianReal 0 V.toNNReal)

namespace Conull
variable {π : Measure E} {L : E → ℝ} {e : Point d → E} {G : Set (Point d)}

/-- The only assumptions on the reporting map needed after the ranking
has been fixed. The two encodings below additionally certify the ranking. -/
theorem adaptivePriorStop_of_map (he : Measurable e) (hp : M.prior.map e = π)
    (g : PositivePayoff d) (hg : g.value = L ∘ e) (hL : Measurable L)
    (hκ : 0 < κ) (hδ : 0 < δ) :
    ∃ t : ℝ, AdaptivePriorStop M π L e g κ hδ t := by
  have pull {f : E → ℝ} (hf : Measurable f) : (∫ x, (f ∘ e) x ∂M.prior) = ∫ y, f y ∂π := by
    rw [← hp,integral_map he.aemeasurable hf.aestronglyMeasurable]
    rfl
  have hmean : g.mean M = ∫ y, L y ∂π := by rw [PositivePayoff.mean,hg,pull hL]
  obtain ⟨t,ht,heq,hu⟩ := g.crossing M hδ
  refine ⟨t,hg,hmean,ht,heq,hu,?_,fun _ hA => g.adaptiveIndex_lln hκ hA hδ ht heq,?_,?_⟩
  · intro A
    refine ⟨g.measurable_adaptiveIndex A hδ, fun n ω => ?_⟩
    obtain ⟨hk,hl⟩ := g.adaptiveIndex_spec A hδ n ω
    exact ⟨hk,sub_neg.mpr hl,fun _ hj hh => sub_nonneg.mpr (g.adaptiveIndex_not_lt A hδ n ω hj hh)⟩
  · rintro f hf ⟨B,hb⟩
    have hm := hf.comp he
    have bc : ∀ x, |(f ∘ e) x| ≤ B := fun x => hb (e x)
    obtain ⟨V,hV,both⟩ := adaptiveBorelTotalCLT M hκ ht.le hm bc
    refine ⟨V,hV,?_⟩
    intro A hA Y
    have hc := both A hA (g.adaptiveIndex A hδ) (g.measurable_adaptiveIndex A hδ)
      (g.adaptiveIndex_lln hκ hA hδ ht heq)
    rw [← pull hf]
    exact ⟨g.measurable_adaptiveObserved A hδ hm,hc,
      g.adaptive_bias_variance hκ hA hδ hm bc hV hc⟩
  · rintro f hf ⟨B,hb⟩
    have hpost : g.posteriorMean M (f ∘ e) = (∫ y, L y * f y ∂π) / (∫ y, L y ∂π) := by
      rw [PositivePayoff.posteriorMean,hmean,hg,← pull (f := fun y => L y * f y) (hL.mul hf)]
      rfl
    rw [← hpost]
    exact adaptiveBorelStoppedPosteriorCLT M g hκ hδ (hf.comp he) (fun x => hb (e x))

/-- A fixed state map serves all scales and tolerances. -/
def AdaptivePriorLaws (M : Model d) (π : Measure E) (L : E → ℝ) (e : Point d → E) : Prop :=
  ∃ g : PositivePayoff d, g.value = L ∘ e ∧ ∀ {κ δ : ℝ}, 0 < κ → ∀ hδ : 0 < δ,
    ∃ t : ℝ, AdaptivePriorStop M π L e g κ hδ t

theorem adaptivePriorLaws_of_map (he : Measurable e) (hp : M.prior.map e = π)
    (hL : Measurable L) (hpL : ∀ y, 0 < L y) (hb : ∃ B : ℝ, ∀ y, |L y| ≤ B) :
    AdaptivePriorLaws M π L e := by
  obtain ⟨B,hb⟩ := hb
  let g : PositivePayoff d := ⟨L ∘ e,hL.comp he,fun x => hpL (e x),B,fun x => hb (e x)⟩
  exact ⟨g,rfl,fun hκ hδ => adaptivePriorStop_of_map he hp g rfl hL hκ hδ⟩

variable [IsProbabilityMeasure π]

theorem ScoreEncoding.live (h : ScoreEncoding M π L e G) (hκ : 0 < κ) (A : AdaptiveRule M)
    (hA : A = rawRule M κ ∨ A = rawOracleRule M κ) (n : ℕ) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, ∀ k,
      (∀ i, A.live n ω k i ∈ G) ∧ A.birth n ω (k+1) ∈ G ∧ A.deleted n ω (k+1) ∈ G :=
  raw_live_conull M hκ A hA h.measurableSet_good h.ae_good n

variable [StandardBorelSpace E] (π : Measure E) [IsProbabilityMeasure π] {m : ℕ}

/-- Atomless scores preserve every strict score comparison and every tie
on the conull set containing all visited points of both samplers. -/
theorem adaptiveAtomlessPriorCLT (hL : Measurable L) [NullSingletonClass (π.map L)]
    (hp : ∀ y, 0 < L y) (hb : ∃ B : ℝ, ∀ y, |L y| ≤ B) (hm : 0 < m) :
    ∃ (e : Point 2 → E) (G : Set (Point 2)),
      ScoreEncoding (Plateau.witness m hm) π L e G ∧
      AdaptivePriorLaws (Plateau.witness m hm) π L e := by
  obtain ⟨e,G,h⟩ := exists_scoreEncoding π hL hm
  exact ⟨e,G,h,adaptivePriorLaws_of_map h.measurable_encode h.map_prior hL hp hb⟩

/-- With arbitrary score atoms the latent rank resolves the plateau using
the coordinate carried by the encoded state. -/
theorem adaptivePriorCLT (hL : Measurable L)
    (hp : ∀ y, 0 < L y) (hb : ∃ B : ℝ, ∀ y, |L y| ≤ B) (hm : 0 < m) :
    ∃ (e : Point 2 → E × ℝ) (G : Set (Point 2)),
      RandomEncoding (Plateau.witness m hm) π L e G ∧
      AdaptivePriorLaws (Plateau.witness m hm) π L (fun x => (e x).1) := by
  obtain ⟨e,G,h⟩ := exists_randomEncoding π hL hm
  exact ⟨e,G,h,adaptivePriorLaws_of_map h.measurable_state h.map_state hL hp hb⟩

end Conull
end ParticleReview
